import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230154 : CertTree := (.conflictDup 0 3 6 9)
theorem t230154_ok : checkTreeNode 11 72 18 [2,1,17,10,8,6,9,4,7,5] [] [] t230154 = true := by
  decide +kernel
def t230153 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230153_ok : checkTreeNode 11 72 18 [2,1,0,10,8,6,9,4,7,5] [17] [] t230153 = true := by
  decide +kernel
def t229407 : CertTree := (.branch false t230153 [(2,t230154)])
theorem t229407_ok : checkTreeNode 11 72 17 [2,1,0,10,8,6,9,4,7,5] [] [] t229407 = true := by
  dsimp only [t229407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230153_ok,t230154_ok]
  decide +kernel
def t227512 : CertTree := (.advance 7 10 t229407)
theorem t227512_ok : checkTreeNode 11 72 16 [2,1,0,10,8,6,9,4,7,5] [] [] t227512 = true := by
  dsimp only [t227512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229407_ok]
  decide +kernel
def t223937 : CertTree := (.conflictDup 1 3 7 10)
theorem t223937_ok : checkTreeNode 11 72 15 [2,1,14,9,7,13,8,4,6,5] [] [] t223937 = true := by
  decide +kernel
def t223936 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223936_ok : checkTreeNode 11 72 15 [2,1,0,9,7,13,8,4,6,5] [14] [] t223936 = true := by
  decide +kernel
def t223935 : CertTree := (.conflictDup 1 3 7 10)
theorem t223935_ok : checkTreeNode 11 72 15 [2,1,14,7,13,9,8,4,6,5] [] [] t223935 = true := by
  decide +kernel
def t223934 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223934_ok : checkTreeNode 11 72 15 [2,1,0,7,13,9,8,4,6,5] [14] [] t223934 = true := by
  decide +kernel
def t223933 : CertTree := (.conflictDup 1 3 7 10)
theorem t223933_ok : checkTreeNode 11 72 15 [2,1,14,7,9,13,8,4,6,5] [] [] t223933 = true := by
  decide +kernel
def t223932 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223932_ok : checkTreeNode 11 72 15 [2,1,0,7,9,13,8,4,6,5] [14] [] t223932 = true := by
  decide +kernel
def t223931 : CertTree := (.advance 5 7 t227512)
theorem t223931_ok : checkTreeNode 11 72 15 [2,1,0,10,8,6,9,4,7,5] [] [] t223931 = true := by
  dsimp only [t223931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227512_ok]
  decide +kernel
def t215494 : CertTree := (.branch false t223936 [(2,t223937)])
theorem t215494_ok : checkTreeNode 11 72 14 [2,1,0,9,7,13,8,4,6,5] [] [] t215494 = true := by
  dsimp only [t215494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223936_ok,t223937_ok]
  decide +kernel
def t215493 : CertTree := (.conflictDup 1 4 6 10)
theorem t215493_ok : checkTreeNode 11 72 14 [2,1,13,9,7,0,8,4,6,5] [] [] t215493 = true := by
  decide +kernel
def t215492 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215492_ok : checkTreeNode 11 72 14 [2,1,0,9,7,0,8,4,6,5] [13] [] t215492 = true := by
  decide +kernel
def t215491 : CertTree := (.branch false t223934 [(2,t223935)])
theorem t215491_ok : checkTreeNode 11 72 14 [2,1,0,7,13,9,8,4,6,5] [] [] t215491 = true := by
  dsimp only [t215491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223934_ok,t223935_ok]
  decide +kernel
def t215490 : CertTree := (.conflictDup 0 4 6 10)
theorem t215490_ok : checkTreeNode 11 72 14 [2,1,13,7,0,9,8,4,6,5] [] [] t215490 = true := by
  decide +kernel
def t215489 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t215489_ok : checkTreeNode 11 72 14 [2,1,0,7,0,9,8,4,6,5] [13] [] t215489 = true := by
  decide +kernel
def t215488 : CertTree := (.branch false t223932 [(2,t223933)])
theorem t215488_ok : checkTreeNode 11 72 14 [2,1,0,7,9,13,8,4,6,5] [] [] t215488 = true := by
  dsimp only [t215488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223932_ok,t223933_ok]
  decide +kernel
def t215487 : CertTree := (.conflictDup 0 4 6 10)
theorem t215487_ok : checkTreeNode 11 72 14 [2,1,13,7,9,0,8,4,6,5] [] [] t215487 = true := by
  decide +kernel
def t215486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215486_ok : checkTreeNode 11 72 14 [2,1,0,7,9,0,8,4,6,5] [13] [] t215486 = true := by
  decide +kernel
def t215485 : CertTree := (.advance 4 6 t223931)
theorem t215485_ok : checkTreeNode 11 72 14 [2,1,0,10,8,6,9,4,7,5] [] [] t215485 = true := by
  dsimp only [t215485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223931_ok]
  decide +kernel
def t198207 : CertTree := (.conflictDup 4 6 6 9)
theorem t198207_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,9,4,6,5] [] [] t198207 = true := by
  decide +kernel
def t198206 : CertTree := (.conflictDup 0 3 7 10)
theorem t198206_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,9,4,6,5] [] [] t198206 = true := by
  decide +kernel
def t198205 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198205_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,9,4,6,5] [12] [] t198205 = true := by
  decide +kernel
def t198204 : CertTree := (.conflictDup 4 6 6 8)
theorem t198204_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,12,4,6,5] [] [] t198204 = true := by
  decide +kernel
def t198203 : CertTree := (.conflictDup 0 3 7 10)
theorem t198203_ok : checkTreeNode 11 72 13 [2,1,12,8,9,7,0,4,6,5] [] [] t198203 = true := by
  decide +kernel
def t198202 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t198202_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,0,4,6,5] [12] [] t198202 = true := by
  decide +kernel
def t198201 : CertTree := (.branch false t215492 [(2,t215493),(5,t215494)])
theorem t198201_ok : checkTreeNode 11 72 13 [2,1,0,9,7,0,8,4,6,5] [] [] t198201 = true := by
  dsimp only [t198201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215492_ok,t215493_ok,t215494_ok]
  decide +kernel
def t198200 : CertTree := (.branch false t215489 [(2,t215490),(4,t215491)])
theorem t198200_ok : checkTreeNode 11 72 13 [2,1,0,7,0,9,8,4,6,5] [] [] t198200 = true := by
  dsimp only [t198200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215489_ok,t215490_ok,t215491_ok]
  decide +kernel
def t198199 : CertTree := (.branch false t215486 [(2,t215487),(5,t215488)])
theorem t198199_ok : checkTreeNode 11 72 13 [2,1,0,7,9,0,8,4,6,5] [] [] t198199 = true := by
  dsimp only [t198199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215486_ok,t215487_ok,t215488_ok]
  decide +kernel
def t198198 : CertTree := (.conflictDup 3 5 6 9)
theorem t198198_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,9,4,6,5] [] [] t198198 = true := by
  decide +kernel
def t198197 : CertTree := (.conflictDup 0 3 7 10)
theorem t198197_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,9,4,6,5] [] [] t198197 = true := by
  decide +kernel
def t198196 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198196_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,9,4,6,5] [12] [] t198196 = true := by
  decide +kernel
def t198195 : CertTree := (.conflictDup 3 5 6 8)
theorem t198195_ok : checkTreeNode 11 72 13 [2,1,0,7,9,8,12,4,6,5] [] [] t198195 = true := by
  decide +kernel
def t198194 : CertTree := (.conflictDup 0 3 7 10)
theorem t198194_ok : checkTreeNode 11 72 13 [2,1,12,7,9,8,0,4,6,5] [] [] t198194 = true := by
  decide +kernel
def t198193 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t198193_ok : checkTreeNode 11 72 13 [2,1,0,7,9,8,0,4,6,5] [12] [] t198193 = true := by
  decide +kernel
def t198192 : CertTree := (.advance 6 8 t215485)
theorem t198192_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,9,4,7,5] [] [] t198192 = true := by
  dsimp only [t198192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215485_ok]
  decide +kernel
def t198191 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t198191_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,12,4,10,5] [] [] t198191 = true := by
  decide +kernel
def t198190 : CertTree := (.conflictDup 3 5 7 10)
theorem t198190_ok : checkTreeNode 11 72 13 [2,1,8,12,7,6,0,4,10,5] [] [] t198190 = true := by
  decide +kernel
def t198189 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198189_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,0,4,10,5] [12] [] t198189 = true := by
  decide +kernel
def t198188 : CertTree := (.conflictDup 5 7 7 9)
theorem t198188_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,10,4,12,5] [] [] t198188 = true := by
  decide +kernel
def t198187 : CertTree := (.conflictDup 2 4 5 8)
theorem t198187_ok : checkTreeNode 11 72 13 [2,1,8,12,7,6,10,4,0,5] [] [] t198187 = true := by
  decide +kernel
def t198186 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198186_ok : checkTreeNode 11 72 13 [2,1,8,0,7,6,10,4,0,5] [12] [] t198186 = true := by
  decide +kernel
def t198185 : CertTree := (.conflictDup 3 5 8 10)
theorem t198185_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,0,4,12,5] [] [] t198185 = true := by
  decide +kernel
def t198184 : CertTree := (.conflictDup 2 4 5 7)
theorem t198184_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,12,4,0,5] [] [] t198184 = true := by
  decide +kernel
def t198183 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198183_ok : checkTreeNode 11 72 13 [2,1,8,10,7,6,0,4,0,5] [12] [] t198183 = true := by
  decide +kernel
def t198182 : CertTree := (.conflictDup 4 6 8 10)
theorem t198182_ok : checkTreeNode 11 72 13 [2,1,7,0,11,6,9,4,12,5] [] [] t198182 = true := by
  decide +kernel
def t198181 : CertTree := (.conflictDup 2 4 5 8)
theorem t198181_ok : checkTreeNode 11 72 13 [2,1,7,12,11,6,9,4,0,5] [] [] t198181 = true := by
  decide +kernel
def t198180 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198180_ok : checkTreeNode 11 72 13 [2,1,7,0,11,6,9,4,0,5] [12] [] t198180 = true := by
  decide +kernel
def t198179 : CertTree := (.conflictDup 0 4 7 10)
theorem t198179_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,0,4,12,5] [] [] t198179 = true := by
  decide +kernel
def t198178 : CertTree := (.conflictDup 2 4 5 7)
theorem t198178_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,12,4,0,5] [] [] t198178 = true := by
  decide +kernel
def t198177 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198177_ok : checkTreeNode 11 72 13 [2,1,7,11,9,6,0,4,0,5] [12] [] t198177 = true := by
  decide +kernel
def t170444 : CertTree := (.branch false t198205 [(2,t198206),(4,t198207)])
theorem t170444_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,9,4,6,5] [] [] t170444 = true := by
  dsimp only [t170444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198205_ok,t198206_ok,t198207_ok]
  decide +kernel
def t170443 : CertTree := (.branch false t198202 [(2,t198203),(6,t198204)])
theorem t170443_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,0,4,6,5] [] [] t170443 = true := by
  dsimp only [t170443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198202_ok,t198203_ok,t198204_ok]
  decide +kernel
def t170442 : CertTree := (.advance 6 8 t198201)
theorem t170442_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,8,4,6,5] [] [] t170442 = true := by
  dsimp only [t170442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198201_ok]
  decide +kernel
def t170441 : CertTree := (.advance 6 8 t198200)
theorem t170441_ok : checkTreeNode 11 72 12 [2,1,0,7,0,9,8,4,6,5] [] [] t170441 = true := by
  dsimp only [t170441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198200_ok]
  decide +kernel
def t170440 : CertTree := (.advance 6 8 t198199)
theorem t170440_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,8,4,6,5] [] [] t170440 = true := by
  dsimp only [t170440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198199_ok]
  decide +kernel
def t170439 : CertTree := (.branch false t198196 [(2,t198197),(4,t198198)])
theorem t170439_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,9,4,6,5] [] [] t170439 = true := by
  dsimp only [t170439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198196_ok,t198197_ok,t198198_ok]
  decide +kernel
def t170438 : CertTree := (.branch false t198193 [(2,t198194),(6,t198195)])
theorem t170438_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,0,4,6,5] [] [] t170438 = true := by
  dsimp only [t170438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198193_ok,t198194_ok,t198195_ok]
  decide +kernel
def t170437 : CertTree := (.conflictDup 5 7 7 10)
theorem t170437_ok : checkTreeNode 11 72 12 [2,1,0,9,7,11,6,4,8,5] [] [] t170437 = true := by
  decide +kernel
def t170436 : CertTree := (.conflictDup 1 3 7 9)
theorem t170436_ok : checkTreeNode 11 72 12 [2,1,11,9,7,0,6,4,8,5] [] [] t170436 = true := by
  decide +kernel
def t170435 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170435_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,6,4,8,5] [11] [] t170435 = true := by
  decide +kernel
def t170434 : CertTree := (.conflictDup 3 5 8 10)
theorem t170434_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,6,4,11,5] [] [] t170434 = true := by
  decide +kernel
def t170433 : CertTree := (.conflictDup 0 3 5 7)
theorem t170433_ok : checkTreeNode 11 72 12 [2,1,11,9,7,8,6,4,0,5] [] [] t170433 = true := by
  decide +kernel
def t170432 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170432_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,6,4,0,5] [11] [] t170432 = true := by
  decide +kernel
def t170431 : CertTree := (.conflictDup 4 6 7 10)
theorem t170431_ok : checkTreeNode 11 72 12 [2,1,0,8,7,11,6,4,9,5] [] [] t170431 = true := by
  decide +kernel
def t170430 : CertTree := (.conflictDup 0 3 8 10)
theorem t170430_ok : checkTreeNode 11 72 12 [2,1,11,8,7,0,6,4,9,5] [] [] t170430 = true := by
  decide +kernel
def t170429 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170429_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,6,4,9,5] [11] [] t170429 = true := by
  decide +kernel
def t170428 : CertTree := (.conflictDup 3 5 6 9)
theorem t170428_ok : checkTreeNode 11 72 12 [2,1,0,7,11,9,6,4,8,5] [] [] t170428 = true := by
  decide +kernel
def t170427 : CertTree := (.conflictDup 1 3 7 9)
theorem t170427_ok : checkTreeNode 11 72 12 [2,1,11,7,0,9,6,4,8,5] [] [] t170427 = true := by
  decide +kernel
def t170426 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170426_ok : checkTreeNode 11 72 12 [2,1,0,7,0,9,6,4,8,5] [11] [] t170426 = true := by
  decide +kernel
def t170425 : CertTree := (.conflictDup 5 7 7 10)
theorem t170425_ok : checkTreeNode 11 72 12 [2,1,0,7,9,11,6,4,8,5] [] [] t170425 = true := by
  decide +kernel
def t170424 : CertTree := (.conflictDup 1 3 7 9)
theorem t170424_ok : checkTreeNode 11 72 12 [2,1,11,7,9,0,6,4,8,5] [] [] t170424 = true := by
  decide +kernel
def t170423 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170423_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,6,4,8,5] [11] [] t170423 = true := by
  decide +kernel
def t170422 : CertTree := (.conflictDup 3 5 8 10)
theorem t170422_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,6,4,11,5] [] [] t170422 = true := by
  decide +kernel
def t170421 : CertTree := (.conflictDup 2 4 5 8)
theorem t170421_ok : checkTreeNode 11 72 12 [2,1,11,7,9,8,6,4,0,5] [] [] t170421 = true := by
  decide +kernel
def t170420 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170420_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,6,4,0,5] [11] [] t170420 = true := by
  decide +kernel
def t170419 : CertTree := (.conflictDup 4 6 6 9)
theorem t170419_ok : checkTreeNode 11 72 12 [2,1,0,7,8,11,6,4,9,5] [] [] t170419 = true := by
  decide +kernel
def t170418 : CertTree := (.conflictDup 0 3 8 10)
theorem t170418_ok : checkTreeNode 11 72 12 [2,1,11,7,8,0,6,4,9,5] [] [] t170418 = true := by
  decide +kernel
def t170417 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170417_ok : checkTreeNode 11 72 12 [2,1,0,7,8,0,6,4,9,5] [11] [] t170417 = true := by
  decide +kernel
def t170416 : CertTree := (.advance 8 10 t198192)
theorem t170416_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,9,4,7,5] [] [] t170416 = true := by
  dsimp only [t170416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198192_ok]
  decide +kernel
def t170415 : CertTree := (.branch false t198189 [(3,t198190),(6,t198191)])
theorem t170415_ok : checkTreeNode 11 72 12 [2,1,8,0,7,6,0,4,10,5] [] [] t170415 = true := by
  dsimp only [t170415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198189_ok,t198190_ok,t198191_ok]
  decide +kernel
def t170414 : CertTree := (.branch false t198186 [(3,t198187),(8,t198188)])
theorem t170414_ok : checkTreeNode 11 72 12 [2,1,8,0,7,6,10,4,0,5] [] [] t170414 = true := by
  dsimp only [t170414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198186_ok,t198187_ok,t198188_ok]
  decide +kernel
def t170413 : CertTree := (.branch false t198183 [(6,t198184),(8,t198185)])
theorem t170413_ok : checkTreeNode 11 72 12 [2,1,8,10,7,6,0,4,0,5] [] [] t170413 = true := by
  dsimp only [t170413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198183_ok,t198184_ok,t198185_ok]
  decide +kernel
def t170412 : CertTree := (.conflictDup 5 7 7 9)
theorem t170412_ok : checkTreeNode 11 72 12 [2,1,7,0,0,6,9,4,11,5] [] [] t170412 = true := by
  decide +kernel
def t170411 : CertTree := (.branch false t198180 [(3,t198181),(8,t198182)])
theorem t170411_ok : checkTreeNode 11 72 12 [2,1,7,0,11,6,9,4,0,5] [] [] t170411 = true := by
  dsimp only [t170411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198180_ok,t198181_ok,t198182_ok]
  decide +kernel
def t170410 : CertTree := (.conflictDup 1 4 5 8)
theorem t170410_ok : checkTreeNode 11 72 12 [2,1,7,11,0,6,9,4,0,5] [] [] t170410 = true := by
  decide +kernel
def t170409 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t170409_ok : checkTreeNode 11 72 12 [2,1,7,0,0,6,9,4,0,5] [11] [] t170409 = true := by
  decide +kernel
def t170408 : CertTree := (.conflictDup 4 6 7 9)
theorem t170408_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,0,4,11,5] [] [] t170408 = true := by
  decide +kernel
def t170407 : CertTree := (.conflictDup 4 6 6 8)
theorem t170407_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,11,4,0,5] [] [] t170407 = true := by
  decide +kernel
def t170406 : CertTree := (.branch false t198177 [(6,t198178),(8,t198179)])
theorem t170406_ok : checkTreeNode 11 72 12 [2,1,7,11,9,6,0,4,0,5] [] [] t170406 = true := by
  dsimp only [t170406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198177_ok,t198178_ok,t198179_ok]
  decide +kernel
def t170405 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170405_ok : checkTreeNode 11 72 12 [2,1,7,0,9,6,0,4,0,5] [11] [] t170405 = true := by
  decide +kernel
def t134408 : CertTree := (.advance 8 10 t170444)
theorem t134408_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,9,4,6,5] [] [] t134408 = true := by
  dsimp only [t134408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170444_ok]
  decide +kernel
def t134407 : CertTree := (.advance 8 10 t170443)
theorem t134407_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,0,4,6,5] [] [] t134407 = true := by
  dsimp only [t134407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170443_ok]
  decide +kernel
def t134406 : CertTree := (.advance 8 10 t170442)
theorem t134406_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,8,4,6,5] [] [] t134406 = true := by
  dsimp only [t134406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170442_ok]
  decide +kernel
def t134405 : CertTree := (.advance 8 10 t170441)
theorem t134405_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,8,4,6,5] [] [] t134405 = true := by
  dsimp only [t134405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170441_ok]
  decide +kernel
def t134404 : CertTree := (.advance 8 10 t170440)
theorem t134404_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,8,4,6,5] [] [] t134404 = true := by
  dsimp only [t134404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170440_ok]
  decide +kernel
def t134403 : CertTree := (.advance 8 10 t170439)
theorem t134403_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,9,4,6,5] [] [] t134403 = true := by
  dsimp only [t134403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170439_ok]
  decide +kernel
def t134402 : CertTree := (.advance 8 10 t170438)
theorem t134402_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,0,4,6,5] [] [] t134402 = true := by
  dsimp only [t134402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170438_ok]
  decide +kernel
def t134401 : CertTree := (.branch false t170435 [(2,t170436),(5,t170437)])
theorem t134401_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,6,4,8,5] [] [] t134401 = true := by
  dsimp only [t134401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170435_ok,t170436_ok,t170437_ok]
  decide +kernel
def t134400 : CertTree := (.branch false t170432 [(2,t170433),(8,t170434)])
theorem t134400_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,6,4,0,5] [] [] t134400 = true := by
  dsimp only [t134400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170432_ok,t170433_ok,t170434_ok]
  decide +kernel
def t134399 : CertTree := (.branch false t170429 [(2,t170430),(5,t170431)])
theorem t134399_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,4,9,5] [] [] t134399 = true := by
  dsimp only [t134399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170429_ok,t170430_ok,t170431_ok]
  decide +kernel
def t134398 : CertTree := (.branch false t170426 [(2,t170427),(4,t170428)])
theorem t134398_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,6,4,8,5] [] [] t134398 = true := by
  dsimp only [t134398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170426_ok,t170427_ok,t170428_ok]
  decide +kernel
def t134397 : CertTree := (.branch false t170423 [(2,t170424),(5,t170425)])
theorem t134397_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,6,4,8,5] [] [] t134397 = true := by
  dsimp only [t134397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170423_ok,t170424_ok,t170425_ok]
  decide +kernel
def t134396 : CertTree := (.branch false t170420 [(2,t170421),(8,t170422)])
theorem t134396_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,6,4,0,5] [] [] t134396 = true := by
  dsimp only [t134396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170420_ok,t170421_ok,t170422_ok]
  decide +kernel
def t134395 : CertTree := (.branch false t170417 [(2,t170418),(5,t170419)])
theorem t134395_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,4,9,5] [] [] t134395 = true := by
  dsimp only [t134395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170417_ok,t170418_ok,t170419_ok]
  decide +kernel
def t134394 : CertTree := (.advance 7 9 t170416)
theorem t134394_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,9,4,7,5] [] [] t134394 = true := by
  dsimp only [t134394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170416_ok]
  decide +kernel
def t134393 : CertTree := (.conflictDup 1 3 7 9)
theorem t134393_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,9,4,7,5] [] [] t134393 = true := by
  decide +kernel
def t134392 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t134392_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,9,4,7,5] [10] [] t134392 = true := by
  decide +kernel
def t134391 : CertTree := (.conflictDup 5 7 7 10)
theorem t134391_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,10,4,7,5] [] [] t134391 = true := by
  decide +kernel
def t134390 : CertTree := (.conflictDup 1 3 7 9)
theorem t134390_ok : checkTreeNode 11 72 11 [2,1,10,9,8,6,0,4,7,5] [] [] t134390 = true := by
  decide +kernel
def t134389 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134389_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,0,4,7,5] [10] [] t134389 = true := by
  decide +kernel
def t134388 : CertTree := (.conflictDup 4 6 7 10)
theorem t134388_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,9,4,7,5] [] [] t134388 = true := by
  decide +kernel
def t134387 : CertTree := (.conflictDup 1 3 7 9)
theorem t134387_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,9,4,7,5] [] [] t134387 = true := by
  decide +kernel
def t134386 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134386_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,9,4,7,5] [10] [] t134386 = true := by
  decide +kernel
def t134385 : CertTree := (.conflictDup 5 7 7 10)
theorem t134385_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,10,4,7,5] [] [] t134385 = true := by
  decide +kernel
def t134384 : CertTree := (.conflictDup 1 3 7 9)
theorem t134384_ok : checkTreeNode 11 72 11 [2,1,10,8,9,6,0,4,7,5] [] [] t134384 = true := by
  decide +kernel
def t134383 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134383_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,0,4,7,5] [10] [] t134383 = true := by
  decide +kernel
def t134382 : CertTree := (.conflictDup 5 7 7 9)
theorem t134382_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,8,4,10,5] [] [] t134382 = true := by
  decide +kernel
def t134381 : CertTree := (.conflictDup 0 3 4 6)
theorem t134381_ok : checkTreeNode 11 72 11 [2,1,10,9,7,6,8,4,0,5] [] [] t134381 = true := by
  decide +kernel
def t134380 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134380_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,8,4,0,5] [10] [] t134380 = true := by
  decide +kernel
def t134379 : CertTree := (.advance 0 3 t170415)
theorem t134379_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,0,4,10,5] [] [] t134379 = true := by
  dsimp only [t134379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170415_ok]
  decide +kernel
def t134378 : CertTree := (.advance 0 3 t170414)
theorem t134378_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,10,4,0,5] [] [] t134378 = true := by
  dsimp only [t134378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170414_ok]
  decide +kernel
def t134377 : CertTree := (.advance 0 3 t170413)
theorem t134377_ok : checkTreeNode 11 72 11 [2,1,8,10,7,6,0,4,0,5] [] [] t134377 = true := by
  dsimp only [t134377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170413_ok]
  decide +kernel
def t134376 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t134376_ok : checkTreeNode 11 72 11 [2,1,8,0,7,6,0,4,0,5] [10] [] t134376 = true := by
  decide +kernel
def t134375 : CertTree := (.conflictDup 3 6 6 9)
theorem t134375_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,10,4,8,5] [] [] t134375 = true := by
  decide +kernel
def t134374 : CertTree := (.conflictDup 0 3 8 10)
theorem t134374_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,0,4,8,5] [] [] t134374 = true := by
  decide +kernel
def t134373 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134373_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,0,4,8,5] [10] [] t134373 = true := by
  decide +kernel
def t134372 : CertTree := (.conflictDup 4 6 8 10)
theorem t134372_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,8,4,10,5] [] [] t134372 = true := by
  decide +kernel
def t134371 : CertTree := (.conflictDup 1 4 5 8)
theorem t134371_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,8,4,0,5] [] [] t134371 = true := by
  decide +kernel
def t134370 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134370_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,8,4,0,5] [10] [] t134370 = true := by
  decide +kernel
def t134369 : CertTree := (.branch false t170409 [(3,t170410),(4,t170411),(8,t170412)])
theorem t134369_ok : checkTreeNode 11 72 11 [2,1,7,0,0,6,9,4,0,5] [] [] t134369 = true := by
  dsimp only [t134369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170409_ok,t170410_ok,t170411_ok,t170412_ok]
  decide +kernel
def t134368 : CertTree := (.branch false t170405 [(3,t170406),(6,t170407),(8,t170408)])
theorem t134368_ok : checkTreeNode 11 72 11 [2,1,7,0,9,6,0,4,0,5] [] [] t134368 = true := by
  dsimp only [t134368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170405_ok,t170406_ok,t170407_ok,t170408_ok]
  decide +kernel
def t95288 : CertTree := (.advance 7 9 t134408)
theorem t95288_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,9,4,6,5] [] [] t95288 = true := by
  dsimp only [t95288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134408_ok]
  decide +kernel
def t95287 : CertTree := (.advance 7 9 t134407)
theorem t95287_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,0,4,6,5] [] [] t95287 = true := by
  dsimp only [t95287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134407_ok]
  decide +kernel
def t95286 : CertTree := (.conflictDup 1 3 7 9)
theorem t95286_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,0,4,6,5] [] [] t95286 = true := by
  decide +kernel
def t95285 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95285_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,4,6,5] [9] [] t95285 = true := by
  decide +kernel
def t95284 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95284_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,8,4,6,5] [] [] t95284 = true := by
  decide +kernel
def t95283 : CertTree := (.advance 7 9 t134406)
theorem t95283_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,8,4,6,5] [] [] t95283 = true := by
  dsimp only [t95283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134406_ok]
  decide +kernel
def t95282 : CertTree := (.conflictDup 1 3 7 9)
theorem t95282_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,8,4,6,5] [] [] t95282 = true := by
  decide +kernel
def t95281 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95281_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,8,4,6,5] [9] [] t95281 = true := by
  decide +kernel
def t95280 : CertTree := (.advance 7 9 t134405)
theorem t95280_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,8,4,6,5] [] [] t95280 = true := by
  dsimp only [t95280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134405_ok]
  decide +kernel
def t95279 : CertTree := (.advance 7 9 t134404)
theorem t95279_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,8,4,6,5] [] [] t95279 = true := by
  dsimp only [t95279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134404_ok]
  decide +kernel
def t95278 : CertTree := (.conflictDup 1 3 7 9)
theorem t95278_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,8,4,6,5] [] [] t95278 = true := by
  decide +kernel
def t95277 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95277_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,8,4,6,5] [9] [] t95277 = true := by
  decide +kernel
def t95276 : CertTree := (.advance 7 9 t134403)
theorem t95276_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,9,4,6,5] [] [] t95276 = true := by
  dsimp only [t95276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134403_ok]
  decide +kernel
def t95275 : CertTree := (.advance 7 9 t134402)
theorem t95275_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,0,4,6,5] [] [] t95275 = true := by
  dsimp only [t95275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134402_ok]
  decide +kernel
def t95274 : CertTree := (.conflictDup 1 3 7 9)
theorem t95274_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,0,4,6,5] [] [] t95274 = true := by
  decide +kernel
def t95273 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95273_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,4,6,5] [9] [] t95273 = true := by
  decide +kernel
def t95272 : CertTree := (.conflictDup 4 6 6 9)
theorem t95272_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,6,4,7,5] [] [] t95272 = true := by
  decide +kernel
def t95271 : CertTree := (.conflictDup 3 5 6 9)
theorem t95271_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,6,4,7,5] [] [] t95271 = true := by
  decide +kernel
def t95270 : CertTree := (.conflictDup 0 3 8 10)
theorem t95270_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,6,4,7,5] [] [] t95270 = true := by
  decide +kernel
def t95269 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95269_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,6,4,7,5] [9] [] t95269 = true := by
  decide +kernel
def t95268 : CertTree := (.dual 9 [(2,p 0x1a29481c318818c2),(1,p 0x314a1c318818c2),(1,p 0x294a)] [])
theorem t95268_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,6,4,7,5] [] [] t95268 = true := by
  decide +kernel
def t95267 : CertTree := (.conflictDup 3 5 6 9)
theorem t95267_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,6,4,7,5] [] [] t95267 = true := by
  decide +kernel
def t95266 : CertTree := (.conflictDup 0 3 8 10)
theorem t95266_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,6,4,7,5] [] [] t95266 = true := by
  decide +kernel
def t95265 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95265_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,6,4,7,5] [9] [] t95265 = true := by
  decide +kernel
def t95264 : CertTree := (.conflictDup 5 7 7 9)
theorem t95264_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,4,9,5] [] [] t95264 = true := by
  decide +kernel
def t95263 : CertTree := (.conflictDup 3 5 5 8)
theorem t95263_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,6,4,0,5] [] [] t95263 = true := by
  decide +kernel
def t95262 : CertTree := (.conflictDup 1 3 6 8)
theorem t95262_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,6,4,0,5] [] [] t95262 = true := by
  decide +kernel
def t95261 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95261_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,4,0,5] [9] [] t95261 = true := by
  decide +kernel
def t95260 : CertTree := (.conflictDup 5 7 7 9)
theorem t95260_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,4,9,5] [] [] t95260 = true := by
  decide +kernel
def t95259 : CertTree := (.conflictDup 3 5 5 8)
theorem t95259_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,6,4,0,5] [] [] t95259 = true := by
  decide +kernel
def t95258 : CertTree := (.conflictDup 1 3 6 8)
theorem t95258_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,6,4,0,5] [] [] t95258 = true := by
  decide +kernel
def t95257 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95257_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,4,0,5] [9] [] t95257 = true := by
  decide +kernel
def t95256 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95256_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,6,4,8,5] [] [] t95256 = true := by
  decide +kernel
def t95255 : CertTree := (.advance 6 8 t134401)
theorem t95255_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,6,4,8,5] [] [] t95255 = true := by
  dsimp only [t95255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134401_ok]
  decide +kernel
def t95254 : CertTree := (.conflictDup 0 3 7 9)
theorem t95254_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,6,4,8,5] [] [] t95254 = true := by
  decide +kernel
def t95253 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95253_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,6,4,8,5] [9] [] t95253 = true := by
  decide +kernel
def t95252 : CertTree := (.conflictDup 5 7 8 10)
theorem t95252_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,4,9,5] [] [] t95252 = true := by
  decide +kernel
def t95251 : CertTree := (.advance 6 8 t134400)
theorem t95251_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,6,4,0,5] [] [] t95251 = true := by
  dsimp only [t95251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134400_ok]
  decide +kernel
def t95250 : CertTree := (.conflictDup 1 3 6 8)
theorem t95250_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,6,4,0,5] [] [] t95250 = true := by
  decide +kernel
def t95249 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95249_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,4,0,5] [9] [] t95249 = true := by
  decide +kernel
def t95248 : CertTree := (.advance 6 8 t134399)
theorem t95248_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,4,9,5] [] [] t95248 = true := by
  dsimp only [t95248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134399_ok]
  decide +kernel
def t95247 : CertTree := (.conflictDup 3 5 5 7)
theorem t95247_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,6,4,0,5] [] [] t95247 = true := by
  decide +kernel
def t95246 : CertTree := (.conflictDup 1 3 6 8)
theorem t95246_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,6,4,0,5] [] [] t95246 = true := by
  decide +kernel
def t95245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95245_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,4,0,5] [9] [] t95245 = true := by
  decide +kernel
def t95244 : CertTree := (.advance 6 8 t134398)
theorem t95244_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,6,4,8,5] [] [] t95244 = true := by
  dsimp only [t95244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134398_ok]
  decide +kernel
def t95243 : CertTree := (.advance 6 8 t134397)
theorem t95243_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,6,4,8,5] [] [] t95243 = true := by
  dsimp only [t95243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134397_ok]
  decide +kernel
def t95242 : CertTree := (.conflictDup 1 4 7 10)
theorem t95242_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,6,4,8,5] [] [] t95242 = true := by
  decide +kernel
def t95241 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95241_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,6,4,8,5] [9] [] t95241 = true := by
  decide +kernel
def t95240 : CertTree := (.conflictDup 5 7 8 10)
theorem t95240_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,4,9,5] [] [] t95240 = true := by
  decide +kernel
def t95239 : CertTree := (.advance 6 8 t134396)
theorem t95239_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,6,4,0,5] [] [] t95239 = true := by
  dsimp only [t95239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134396_ok]
  decide +kernel
def t95238 : CertTree := (.conflictDup 1 3 6 8)
theorem t95238_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,6,4,0,5] [] [] t95238 = true := by
  decide +kernel
def t95237 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95237_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,4,0,5] [9] [] t95237 = true := by
  decide +kernel
def t95236 : CertTree := (.advance 6 8 t134395)
theorem t95236_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,4,9,5] [] [] t95236 = true := by
  dsimp only [t95236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134395_ok]
  decide +kernel
def t95235 : CertTree := (.conflictDup 3 5 5 7)
theorem t95235_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,6,4,0,5] [] [] t95235 = true := by
  decide +kernel
def t95234 : CertTree := (.conflictDup 1 3 6 8)
theorem t95234_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,6,4,0,5] [] [] t95234 = true := by
  decide +kernel
def t95233 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95233_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,4,0,5] [9] [] t95233 = true := by
  decide +kernel
def t95232 : CertTree := (.branch false t134392 [(2,t134393),(3,t134394)])
theorem t95232_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,9,4,7,5] [] [] t95232 = true := by
  dsimp only [t95232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134392_ok,t134393_ok,t134394_ok]
  decide +kernel
def t95231 : CertTree := (.branch false t134389 [(2,t134390),(6,t134391)])
theorem t95231_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,0,4,7,5] [] [] t95231 = true := by
  dsimp only [t95231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134389_ok,t134390_ok,t134391_ok]
  decide +kernel
def t95230 : CertTree := (.conflictDup 0 3 8 10)
theorem t95230_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,0,4,7,5] [] [] t95230 = true := by
  decide +kernel
def t95229 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95229_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,4,7,5] [9] [] t95229 = true := by
  decide +kernel
def t95228 : CertTree := (.branch false t134386 [(2,t134387),(4,t134388)])
theorem t95228_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,9,4,7,5] [] [] t95228 = true := by
  dsimp only [t95228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134386_ok,t134387_ok,t134388_ok]
  decide +kernel
def t95227 : CertTree := (.branch false t134383 [(2,t134384),(6,t134385)])
theorem t95227_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,0,4,7,5] [] [] t95227 = true := by
  dsimp only [t95227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134383_ok,t134384_ok,t134385_ok]
  decide +kernel
def t95226 : CertTree := (.conflictDup 0 3 8 10)
theorem t95226_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,0,4,7,5] [] [] t95226 = true := by
  decide +kernel
def t95225 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95225_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,4,7,5] [9] [] t95225 = true := by
  decide +kernel
def t95224 : CertTree := (.conflictDup 4 6 8 10)
theorem t95224_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,4,9,5] [] [] t95224 = true := by
  decide +kernel
def t95223 : CertTree := (.conflictDup 3 5 5 8)
theorem t95223_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,7,4,0,5] [] [] t95223 = true := by
  decide +kernel
def t95222 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t95222_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,7,4,0,5] [] [] t95222 = true := by
  decide +kernel
def t95221 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95221_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,4,0,5] [9] [] t95221 = true := by
  decide +kernel
def t95220 : CertTree := (.conflictDup 5 7 7 9)
theorem t95220_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,4,9,5] [] [] t95220 = true := by
  decide +kernel
def t95219 : CertTree := (.conflictDup 3 5 5 8)
theorem t95219_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,7,4,0,5] [] [] t95219 = true := by
  decide +kernel
def t95218 : CertTree := (.conflictDup 2 4 5 8)
theorem t95218_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,7,4,0,5] [] [] t95218 = true := by
  decide +kernel
def t95217 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95217_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,4,0,5] [9] [] t95217 = true := by
  decide +kernel
def t95216 : CertTree := (.conflictDup 5 7 8 10)
theorem t95216_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,8,4,9,5] [] [] t95216 = true := by
  decide +kernel
def t95215 : CertTree := (.branch false t134380 [(2,t134381),(8,t134382)])
theorem t95215_ok : checkTreeNode 11 72 10 [2,1,0,9,7,6,8,4,0,5] [] [] t95215 = true := by
  dsimp only [t95215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134380_ok,t134381_ok,t134382_ok]
  decide +kernel
def t95214 : CertTree := (.conflictDup 0 3 6 8)
theorem t95214_ok : checkTreeNode 11 72 10 [2,1,9,0,7,6,8,4,0,5] [] [] t95214 = true := by
  decide +kernel
def t95213 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95213_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,8,4,0,5] [9] [] t95213 = true := by
  decide +kernel
def t95212 : CertTree := (.conflictDup 4 6 7 9)
theorem t95212_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,4,9,5] [] [] t95212 = true := by
  decide +kernel
def t95211 : CertTree := (.conflictDup 4 6 6 8)
theorem t95211_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,9,4,0,5] [] [] t95211 = true := by
  decide +kernel
def t95210 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t95210_ok : checkTreeNode 11 72 10 [2,1,9,8,7,6,0,4,0,5] [] [] t95210 = true := by
  decide +kernel
def t95209 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95209_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,4,0,5] [9] [] t95209 = true := by
  decide +kernel
def t95208 : CertTree := (.branch false t134376 [(3,t134377),(6,t134378),(8,t134379)])
theorem t95208_ok : checkTreeNode 11 72 10 [2,1,8,0,7,6,0,4,0,5] [] [] t95208 = true := by
  dsimp only [t95208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134376_ok,t134377_ok,t134378_ok,t134379_ok]
  decide +kernel
def t95207 : CertTree := (.conflictDup 6 8 8 10)
theorem t95207_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,9,4,8,5] [] [] t95207 = true := by
  decide +kernel
def t95206 : CertTree := (.branch false t134373 [(2,t134374),(6,t134375)])
theorem t95206_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,0,4,8,5] [] [] t95206 = true := by
  dsimp only [t95206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134373_ok,t134374_ok,t134375_ok]
  decide +kernel
def t95205 : CertTree := (.conflictDup 1 4 7 10)
theorem t95205_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,0,4,8,5] [] [] t95205 = true := by
  decide +kernel
def t95204 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95204_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,4,8,5] [9] [] t95204 = true := by
  decide +kernel
def t95203 : CertTree := (.conflictDup 5 7 8 10)
theorem t95203_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,4,9,5] [] [] t95203 = true := by
  decide +kernel
def t95202 : CertTree := (.branch false t134370 [(2,t134371),(8,t134372)])
theorem t95202_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,8,4,0,5] [] [] t95202 = true := by
  dsimp only [t95202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134370_ok,t134371_ok,t134372_ok]
  decide +kernel
def t95201 : CertTree := (.conflictDup 0 3 6 8)
theorem t95201_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,8,4,0,5] [] [] t95201 = true := by
  decide +kernel
def t95200 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95200_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,4,0,5] [9] [] t95200 = true := by
  decide +kernel
def t95199 : CertTree := (.conflictDup 4 6 8 10)
theorem t95199_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,4,9,5] [] [] t95199 = true := by
  decide +kernel
def t95198 : CertTree := (.conflictDup 3 5 5 7)
theorem t95198_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,9,4,0,5] [] [] t95198 = true := by
  decide +kernel
def t95197 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t95197_ok : checkTreeNode 11 72 10 [2,1,9,7,8,6,0,4,0,5] [] [] t95197 = true := by
  decide +kernel
def t95196 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95196_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,4,0,5] [9] [] t95196 = true := by
  decide +kernel
def t95195 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t95195_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,0,4,9,5] [] [] t95195 = true := by
  decide +kernel
def t95194 : CertTree := (.advance 0 3 t134369)
theorem t95194_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,9,4,0,5] [] [] t95194 = true := by
  dsimp only [t95194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134369_ok]
  decide +kernel
def t95193 : CertTree := (.advance 0 3 t134368)
theorem t95193_ok : checkTreeNode 11 72 10 [2,1,7,0,9,6,0,4,0,5] [] [] t95193 = true := by
  dsimp only [t95193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134368_ok]
  decide +kernel
def t95192 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t95192_ok : checkTreeNode 11 72 10 [2,1,7,9,0,6,0,4,0,5] [] [] t95192 = true := by
  decide +kernel
def t95191 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t95191_ok : checkTreeNode 11 72 10 [2,1,7,0,0,6,0,4,0,5] [9] [] t95191 = true := by
  decide +kernel
def t58094 : CertTree := (.conflictDup 5 7 7 10)
theorem t58094_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,4,6,5] [] [] t58094 = true := by
  decide +kernel
def t58093 : CertTree := (.conflictDup 4 6 7 10)
theorem t58093_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,4,6,5] [] [] t58093 = true := by
  decide +kernel
def t58092 : CertTree := (.branch false t95285 [(2,t95286),(4,t95287),(6,t95288)])
theorem t58092_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,4,6,5] [] [] t58092 = true := by
  dsimp only [t58092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95285_ok,t95286_ok,t95287_ok,t95288_ok]
  decide +kernel
def t58091 : CertTree := (.conflictDup 0 3 8 10)
theorem t58091_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,4,6,5] [] [] t58091 = true := by
  decide +kernel
def t58090 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58090_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,4,6,5] [8] [] t58090 = true := by
  decide +kernel
def t58089 : CertTree := (.branch false t95281 [(2,t95282),(3,t95283),(5,t95284)])
theorem t58089_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,4,6,5] [] [] t58089 = true := by
  dsimp only [t58089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95281_ok,t95282_ok,t95283_ok,t95284_ok]
  decide +kernel
def t58088 : CertTree := (.conflictDup 4 6 7 10)
theorem t58088_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,4,6,5] [] [] t58088 = true := by
  decide +kernel
def t58087 : CertTree := (.conflictDup 3 5 7 10)
theorem t58087_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,4,6,5] [] [] t58087 = true := by
  decide +kernel
def t58086 : CertTree := (.conflictDup 0 3 8 10)
theorem t58086_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,4,6,5] [] [] t58086 = true := by
  decide +kernel
def t58085 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58085_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,4,6,5] [8] [] t58085 = true := by
  decide +kernel
def t58084 : CertTree := (.branch false t95277 [(2,t95278),(4,t95279),(5,t95280)])
theorem t58084_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,4,6,5] [] [] t58084 = true := by
  dsimp only [t58084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95277_ok,t95278_ok,t95279_ok,t95280_ok]
  decide +kernel
def t58083 : CertTree := (.branch false t95273 [(2,t95274),(4,t95275),(6,t95276)])
theorem t58083_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,4,6,5] [] [] t58083 = true := by
  dsimp only [t58083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95273_ok,t95274_ok,t95275_ok,t95276_ok]
  decide +kernel
def t58082 : CertTree := (.conflictDup 3 5 7 10)
theorem t58082_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,4,6,5] [] [] t58082 = true := by
  decide +kernel
def t58081 : CertTree := (.conflictDup 0 3 8 10)
theorem t58081_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,4,6,5] [] [] t58081 = true := by
  decide +kernel
def t58080 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58080_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,4,6,5] [8] [] t58080 = true := by
  decide +kernel
def t58079 : CertTree := (.dual 10000 [(1667,p 0x34b1c318818c2),(1666,p 0x3491c318818c2),(1667,p 0x162108)] [])
theorem t58079_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,6,4,7,5] [] [] t58079 = true := by
  decide +kernel
def t58078 : CertTree := (.branch false t95269 [(2,t95270),(3,t95271),(5,t95272)])
theorem t58078_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,6,4,7,5] [] [] t58078 = true := by
  dsimp only [t58078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95269_ok,t95270_ok,t95271_ok,t95272_ok]
  decide +kernel
def t58077 : CertTree := (.branch false t95265 [(2,t95266),(4,t95267),(5,t95268)])
theorem t58077_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,6,4,7,5] [] [] t58077 = true := by
  dsimp only [t58077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95265_ok,t95266_ok,t95267_ok,t95268_ok]
  decide +kernel
def t58076 : CertTree := (.conflictDup 0 3 7 9)
theorem t58076_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,6,4,7,5] [] [] t58076 = true := by
  decide +kernel
def t58075 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t58075_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,6,4,7,5] [8] [] t58075 = true := by
  decide +kernel
def t58074 : CertTree := (.conflictDup 5 7 8 10)
theorem t58074_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,4,8,5] [] [] t58074 = true := by
  decide +kernel
def t58073 : CertTree := (.branch false t95261 [(2,t95262),(3,t95263),(8,t95264)])
theorem t58073_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,6,4,0,5] [] [] t58073 = true := by
  dsimp only [t58073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95261_ok,t95262_ok,t95263_ok,t95264_ok]
  decide +kernel
def t58072 : CertTree := (.branch false t95257 [(2,t95258),(4,t95259),(8,t95260)])
theorem t58072_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,6,4,0,5] [] [] t58072 = true := by
  dsimp only [t58072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95257_ok,t95258_ok,t95259_ok,t95260_ok]
  decide +kernel
def t58071 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t58071_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,6,4,0,5] [] [] t58071 = true := by
  decide +kernel
def t58070 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58070_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,4,0,5] [8] [] t58070 = true := by
  decide +kernel
def t58069 : CertTree := (.branch false t95253 [(2,t95254),(3,t95255),(5,t95256)])
theorem t58069_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,4,8,5] [] [] t58069 = true := by
  dsimp only [t58069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95253_ok,t95254_ok,t95255_ok,t95256_ok]
  decide +kernel
def t58068 : CertTree := (.branch false t95249 [(2,t95250),(3,t95251),(8,t95252)])
theorem t58068_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,6,4,0,5] [] [] t58068 = true := by
  dsimp only [t58068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95249_ok,t95250_ok,t95251_ok,t95252_ok]
  decide +kernel
def t58067 : CertTree := (.branch false t95245 [(2,t95246),(5,t95247),(8,t95248)])
theorem t58067_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,6,4,0,5] [] [] t58067 = true := by
  dsimp only [t58067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95245_ok,t95246_ok,t95247_ok,t95248_ok]
  decide +kernel
def t58066 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t58066_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,6,4,0,5] [] [] t58066 = true := by
  decide +kernel
def t58065 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58065_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,4,0,5] [8] [] t58065 = true := by
  decide +kernel
def t58064 : CertTree := (.branch false t95241 [(2,t95242),(4,t95243),(5,t95244)])
theorem t58064_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,4,8,5] [] [] t58064 = true := by
  dsimp only [t58064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95241_ok,t95242_ok,t95243_ok,t95244_ok]
  decide +kernel
def t58063 : CertTree := (.branch false t95237 [(2,t95238),(4,t95239),(8,t95240)])
theorem t58063_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,6,4,0,5] [] [] t58063 = true := by
  dsimp only [t58063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95237_ok,t95238_ok,t95239_ok,t95240_ok]
  decide +kernel
def t58062 : CertTree := (.branch false t95233 [(2,t95234),(5,t95235),(8,t95236)])
theorem t58062_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,6,4,0,5] [] [] t58062 = true := by
  dsimp only [t58062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95233_ok,t95234_ok,t95235_ok,t95236_ok]
  decide +kernel
def t58061 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t58061_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,6,4,0,5] [] [] t58061 = true := by
  decide +kernel
def t58060 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58060_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,4,0,5] [8] [] t58060 = true := by
  decide +kernel
def t58059 : CertTree := (.conflictDup 6 8 8 10)
theorem t58059_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,4,7,5] [] [] t58059 = true := by
  decide +kernel
def t58058 : CertTree := (.branch false t95229 [(2,t95230),(3,t95231),(6,t95232)])
theorem t58058_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,4,7,5] [] [] t58058 = true := by
  dsimp only [t58058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95229_ok,t95230_ok,t95231_ok,t95232_ok]
  decide +kernel
def t58057 : CertTree := (.branch false t95225 [(2,t95226),(4,t95227),(6,t95228)])
theorem t58057_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,4,7,5] [] [] t58057 = true := by
  dsimp only [t58057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95225_ok,t95226_ok,t95227_ok,t95228_ok]
  decide +kernel
def t58056 : CertTree := (.conflictDup 0 3 7 9)
theorem t58056_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,4,7,5] [] [] t58056 = true := by
  decide +kernel
def t58055 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58055_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,4,7,5] [8] [] t58055 = true := by
  decide +kernel
def t58054 : CertTree := (.conflictDup 5 7 8 10)
theorem t58054_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,4,8,5] [] [] t58054 = true := by
  decide +kernel
def t58053 : CertTree := (.branch false t95221 [(2,t95222),(3,t95223),(8,t95224)])
theorem t58053_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,7,4,0,5] [] [] t58053 = true := by
  dsimp only [t58053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95221_ok,t95222_ok,t95223_ok,t95224_ok]
  decide +kernel
def t58052 : CertTree := (.branch false t95217 [(2,t95218),(4,t95219),(8,t95220)])
theorem t58052_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,7,4,0,5] [] [] t58052 = true := by
  dsimp only [t58052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95217_ok,t95218_ok,t95219_ok,t95220_ok]
  decide +kernel
def t58051 : CertTree := (.conflictDup 0 3 6 8)
theorem t58051_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,7,4,0,5] [] [] t58051 = true := by
  decide +kernel
def t58050 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58050_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,4,0,5] [8] [] t58050 = true := by
  decide +kernel
def t58049 : CertTree := (.conflictDup 4 6 8 10)
theorem t58049_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,4,8,5] [] [] t58049 = true := by
  decide +kernel
def t58048 : CertTree := (.branch false t95213 [(2,t95214),(3,t95215),(8,t95216)])
theorem t58048_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,4,0,5] [] [] t58048 = true := by
  dsimp only [t58048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95213_ok,t95214_ok,t95215_ok,t95216_ok]
  decide +kernel
def t58047 : CertTree := (.branch false t95209 [(2,t95210),(6,t95211),(8,t95212)])
theorem t58047_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,4,0,5] [] [] t58047 = true := by
  dsimp only [t58047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95209_ok,t95210_ok,t95211_ok,t95212_ok]
  decide +kernel
def t58046 : CertTree := (.advance 1 3 t95208)
theorem t58046_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,4,0,5] [] [] t58046 = true := by
  dsimp only [t58046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95208_ok]
  decide +kernel
def t58045 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58045_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,4,0,5] [8] [] t58045 = true := by
  decide +kernel
def t58044 : CertTree := (.branch false t95204 [(2,t95205),(4,t95206),(6,t95207)])
theorem t58044_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,4,8,5] [] [] t58044 = true := by
  dsimp only [t58044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95204_ok,t95205_ok,t95206_ok,t95207_ok]
  decide +kernel
def t58043 : CertTree := (.branch false t95200 [(2,t95201),(4,t95202),(8,t95203)])
theorem t58043_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,4,0,5] [] [] t58043 = true := by
  dsimp only [t58043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95200_ok,t95201_ok,t95202_ok,t95203_ok]
  decide +kernel
def t58042 : CertTree := (.branch false t95196 [(2,t95197),(6,t95198),(8,t95199)])
theorem t58042_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,4,0,5] [] [] t58042 = true := by
  dsimp only [t58042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95196_ok,t95197_ok,t95198_ok,t95199_ok]
  decide +kernel
def t58041 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t58041_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,4,0,5] [] [] t58041 = true := by
  decide +kernel
def t58040 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58040_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,4,0,5] [8] [] t58040 = true := by
  decide +kernel
def t58039 : CertTree := (.branch false t95191 [(3,t95192),(4,t95193),(6,t95194),(8,t95195)])
theorem t58039_ok : checkTreeNode 11 72 9 [2,1,7,0,0,6,0,4,0,5] [] [] t58039 = true := by
  dsimp only [t58039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95191_ok,t95192_ok,t95193_ok,t95194_ok,t95195_ok]
  decide +kernel
def t29741 : CertTree := (.conflictDup 6 8 8 10)
theorem t29741_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,4,6,5] [] [] t29741 = true := by
  decide +kernel
def t29740 : CertTree := (.branch false t58090 [(2,t58091),(3,t58092),(4,t58093),(6,t58094)])
theorem t29740_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,4,6,5] [] [] t29740 = true := by
  dsimp only [t29740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58090_ok,t58091_ok,t58092_ok,t58093_ok,t58094_ok]
  decide +kernel
def t29739 : CertTree := (.branch false t58085 [(2,t58086),(3,t58087),(5,t58088),(6,t58089)])
theorem t29739_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,4,6,5] [] [] t29739 = true := by
  dsimp only [t29739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58085_ok,t58086_ok,t58087_ok,t58088_ok,t58089_ok]
  decide +kernel
def t29738 : CertTree := (.branch false t58080 [(2,t58081),(4,t58082),(5,t58083),(6,t58084)])
theorem t29738_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,4,6,5] [] [] t29738 = true := by
  dsimp only [t29738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58080_ok,t58081_ok,t58082_ok,t58083_ok,t58084_ok]
  decide +kernel
def t29737 : CertTree := (.conflictDup 0 3 7 9)
theorem t29737_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,4,6,5] [] [] t29737 = true := by
  decide +kernel
def t29736 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t29736_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,4,6,5] [7] [] t29736 = true := by
  decide +kernel
def t29735 : CertTree := (.branch false t58075 [(2,t58076),(3,t58077),(4,t58078),(5,t58079)])
theorem t29735_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,4,7,5] [] [] t29735 = true := by
  dsimp only [t29735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58075_ok,t58076_ok,t58077_ok,t58078_ok,t58079_ok]
  decide +kernel
def t29734 : CertTree := (.branch false t58070 [(2,t58071),(3,t58072),(4,t58073),(8,t58074)])
theorem t29734_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,6,4,0,5] [] [] t29734 = true := by
  dsimp only [t29734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58070_ok,t58071_ok,t58072_ok,t58073_ok,t58074_ok]
  decide +kernel
def t29733 : CertTree := (.branch false t58065 [(2,t58066),(3,t58067),(5,t58068),(8,t58069)])
theorem t29733_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,6,4,0,5] [] [] t29733 = true := by
  dsimp only [t29733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58065_ok,t58066_ok,t58067_ok,t58068_ok,t58069_ok]
  decide +kernel
def t29732 : CertTree := (.branch false t58060 [(2,t58061),(4,t58062),(5,t58063),(8,t58064)])
theorem t29732_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,6,4,0,5] [] [] t29732 = true := by
  dsimp only [t29732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58060_ok,t58061_ok,t58062_ok,t58063_ok,t58064_ok]
  decide +kernel
def t29731 : CertTree := (.conflictDup 0 3 6 8)
theorem t29731_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,6,4,0,5] [] [] t29731 = true := by
  decide +kernel
def t29730 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t29730_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,4,0,5] [7] [] t29730 = true := by
  decide +kernel
def t29729 : CertTree := (.branch false t58055 [(2,t58056),(3,t58057),(4,t58058),(6,t58059)])
theorem t29729_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,4,7,5] [] [] t29729 = true := by
  dsimp only [t29729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58055_ok,t58056_ok,t58057_ok,t58058_ok,t58059_ok]
  decide +kernel
def t29728 : CertTree := (.branch false t58050 [(2,t58051),(3,t58052),(4,t58053),(8,t58054)])
theorem t29728_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,4,0,5] [] [] t29728 = true := by
  dsimp only [t29728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58050_ok,t58051_ok,t58052_ok,t58053_ok,t58054_ok]
  decide +kernel
def t29727 : CertTree := (.branch false t58045 [(2,t58046),(3,t58047),(6,t58048),(8,t58049)])
theorem t29727_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,4,0,5] [] [] t29727 = true := by
  dsimp only [t29727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58045_ok,t58046_ok,t58047_ok,t58048_ok,t58049_ok]
  decide +kernel
def t29726 : CertTree := (.branch false t58040 [(2,t58041),(4,t58042),(6,t58043),(8,t58044)])
theorem t29726_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,4,0,5] [] [] t29726 = true := by
  dsimp only [t29726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58040_ok,t58041_ok,t58042_ok,t58043_ok,t58044_ok]
  decide +kernel
def t29725 : CertTree := (.advance 1 3 t58039)
theorem t29725_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,4,0,5] [] [] t29725 = true := by
  dsimp only [t29725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58039_ok]
  decide +kernel
def t29724 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t29724_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,4,0,5] [7] [] t29724 = true := by
  decide +kernel
def t12299 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12299_ok : checkTreeNode 11 72 7 [2,1,6,5,0,0,0,0,4,0] [] [] t12299 = true := by
  decide +kernel
def t12298 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12298_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,0,4,0] [6] [] t12298 = true := by
  decide +kernel
def t12297 : CertTree := (.branch false t29736 [(2,t29737),(3,t29738),(4,t29739),(5,t29740),(6,t29741)])
theorem t12297_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,4,6,5] [] [] t12297 = true := by
  dsimp only [t12297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29736_ok,t29737_ok,t29738_ok,t29739_ok,t29740_ok,t29741_ok]
  decide +kernel
def t12296 : CertTree := (.branch false t29730 [(2,t29731),(3,t29732),(4,t29733),(5,t29734),(8,t29735)])
theorem t12296_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,4,0,5] [] [] t12296 = true := by
  dsimp only [t12296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29730_ok,t29731_ok,t29732_ok,t29733_ok,t29734_ok,t29735_ok]
  decide +kernel
def t12295 : CertTree := (.branch false t29724 [(2,t29725),(3,t29726),(4,t29727),(6,t29728),(8,t29729)])
theorem t12295_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,4,0,5] [] [] t12295 = true := by
  dsimp only [t12295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29724_ok,t29725_ok,t29726_ok,t29727_ok,t29728_ok,t29729_ok]
  decide +kernel
end Pure11L72
