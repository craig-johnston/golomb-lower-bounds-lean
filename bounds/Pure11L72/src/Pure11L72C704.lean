import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221951 : CertTree := (.conflictDup 0 3 6 9)
theorem t221951_ok : checkTreeNode 11 72 15 [1,4,14,3,10,12,11,6,2,7] [] [] t221951 = true := by
  decide +kernel
def t221950 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221950_ok : checkTreeNode 11 72 15 [1,4,0,3,10,12,11,6,2,7] [14] [] t221950 = true := by
  decide +kernel
def t221949 : CertTree := (.conflictDup 2 5 6 10)
theorem t221949_ok : checkTreeNode 11 72 15 [1,4,14,3,10,11,12,6,2,7] [] [] t221949 = true := by
  decide +kernel
def t221948 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221948_ok : checkTreeNode 11 72 15 [1,4,0,3,10,11,12,6,2,7] [14] [] t221948 = true := by
  decide +kernel
def t211199 : CertTree := (.conflictDup 0 3 6 9)
theorem t211199_ok : checkTreeNode 11 72 14 [1,4,13,3,11,12,10,6,2,7] [] [] t211199 = true := by
  decide +kernel
def t211198 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211198_ok : checkTreeNode 11 72 14 [1,4,0,3,11,12,10,6,2,7] [13] [] t211198 = true := by
  decide +kernel
def t211197 : CertTree := (.conflictDup 2 5 6 10)
theorem t211197_ok : checkTreeNode 11 72 14 [1,4,13,3,11,10,12,6,2,7] [] [] t211197 = true := by
  decide +kernel
def t211196 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211196_ok : checkTreeNode 11 72 14 [1,4,0,3,11,10,12,6,2,7] [13] [] t211196 = true := by
  decide +kernel
def t211195 : CertTree := (.branch false t221950 [(2,t221951)])
theorem t211195_ok : checkTreeNode 11 72 14 [1,4,0,3,10,12,11,6,2,7] [] [] t211195 = true := by
  dsimp only [t211195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221950_ok,t221951_ok]
  decide +kernel
def t211194 : CertTree := (.branch false t221948 [(2,t221949)])
theorem t211194_ok : checkTreeNode 11 72 14 [1,4,0,3,10,11,12,6,2,7] [] [] t211194 = true := by
  dsimp only [t211194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221948_ok,t221949_ok]
  decide +kernel
def t211193 : CertTree := (.conflictDup 5 7 7 10)
theorem t211193_ok : checkTreeNode 11 72 14 [1,4,0,3,8,13,6,10,2,7] [] [] t211193 = true := by
  decide +kernel
def t211192 : CertTree := (.conflictDup 0 3 6 9)
theorem t211192_ok : checkTreeNode 11 72 14 [1,4,13,3,8,0,6,10,2,7] [] [] t211192 = true := by
  decide +kernel
def t211191 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211191_ok : checkTreeNode 11 72 14 [1,4,0,3,8,0,6,10,2,7] [13] [] t211191 = true := by
  decide +kernel
def t211190 : CertTree := (.conflictDup 5 7 7 10)
theorem t211190_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,13,10,2,7] [] [] t211190 = true := by
  decide +kernel
def t211189 : CertTree := (.conflictDup 1 3 3 6)
theorem t211189_ok : checkTreeNode 11 72 14 [1,4,13,3,8,6,0,10,2,7] [] [] t211189 = true := by
  decide +kernel
def t211188 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t211188_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,0,10,2,7] [13] [] t211188 = true := by
  decide +kernel
def t211187 : CertTree := (.conflictDup 5 7 7 10)
theorem t211187_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,13,7,2,10] [] [] t211187 = true := by
  decide +kernel
def t211186 : CertTree := (.conflictDup 1 3 3 6)
theorem t211186_ok : checkTreeNode 11 72 14 [1,4,13,3,8,6,0,7,2,10] [] [] t211186 = true := by
  decide +kernel
def t211185 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211185_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,0,7,2,10] [13] [] t211185 = true := by
  decide +kernel
def t190191 : CertTree := (.conflictDup 3 5 7 10)
theorem t190191_ok : checkTreeNode 11 72 13 [1,4,0,3,12,11,10,6,2,7] [] [] t190191 = true := by
  decide +kernel
def t190190 : CertTree := (.conflictDup 2 4 7 10)
theorem t190190_ok : checkTreeNode 11 72 13 [1,4,12,3,0,11,10,6,2,7] [] [] t190190 = true := by
  decide +kernel
def t190189 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190189_ok : checkTreeNode 11 72 13 [1,4,0,3,0,11,10,6,2,7] [12] [] t190189 = true := by
  decide +kernel
def t190188 : CertTree := (.branch false t211198 [(2,t211199)])
theorem t190188_ok : checkTreeNode 11 72 13 [1,4,0,3,11,12,10,6,2,7] [] [] t190188 = true := by
  dsimp only [t190188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211198_ok,t211199_ok]
  decide +kernel
def t190187 : CertTree := (.conflictDup 2 4 7 10)
theorem t190187_ok : checkTreeNode 11 72 13 [1,4,12,3,11,0,10,6,2,7] [] [] t190187 = true := by
  decide +kernel
def t190186 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190186_ok : checkTreeNode 11 72 13 [1,4,0,3,11,0,10,6,2,7] [12] [] t190186 = true := by
  decide +kernel
def t190185 : CertTree := (.conflictDup 3 5 7 10)
theorem t190185_ok : checkTreeNode 11 72 13 [1,4,0,3,12,10,11,6,2,7] [] [] t190185 = true := by
  decide +kernel
def t190184 : CertTree := (.conflictDup 2 4 7 10)
theorem t190184_ok : checkTreeNode 11 72 13 [1,4,12,3,0,10,11,6,2,7] [] [] t190184 = true := by
  decide +kernel
def t190183 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190183_ok : checkTreeNode 11 72 13 [1,4,0,3,0,10,11,6,2,7] [12] [] t190183 = true := by
  decide +kernel
def t190182 : CertTree := (.branch false t211196 [(2,t211197)])
theorem t190182_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,12,6,2,7] [] [] t190182 = true := by
  dsimp only [t190182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211196_ok,t211197_ok]
  decide +kernel
def t190181 : CertTree := (.conflictDup 2 4 7 10)
theorem t190181_ok : checkTreeNode 11 72 13 [1,4,12,3,11,10,0,6,2,7] [] [] t190181 = true := by
  decide +kernel
def t190180 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190180_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,0,6,2,7] [12] [] t190180 = true := by
  decide +kernel
def t190179 : CertTree := (.advance 3 5 t211195)
theorem t190179_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,11,6,2,7] [] [] t190179 = true := by
  dsimp only [t190179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211195_ok]
  decide +kernel
def t190178 : CertTree := (.conflictDup 2 4 7 10)
theorem t190178_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,11,6,2,7] [] [] t190178 = true := by
  decide +kernel
def t190177 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190177_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,11,6,2,7] [12] [] t190177 = true := by
  decide +kernel
def t190176 : CertTree := (.advance 3 5 t211194)
theorem t190176_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,12,6,2,7] [] [] t190176 = true := by
  dsimp only [t190176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211194_ok]
  decide +kernel
def t190175 : CertTree := (.conflictDup 2 4 7 10)
theorem t190175_ok : checkTreeNode 11 72 13 [1,4,12,3,10,11,0,6,2,7] [] [] t190175 = true := by
  decide +kernel
def t190174 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190174_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,0,6,2,7] [12] [] t190174 = true := by
  decide +kernel
def t190173 : CertTree := (.branch false t211191 [(2,t211192),(5,t211193)])
theorem t190173_ok : checkTreeNode 11 72 13 [1,4,0,3,8,0,6,10,2,7] [] [] t190173 = true := by
  dsimp only [t190173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211191_ok,t211192_ok,t211193_ok]
  decide +kernel
def t190172 : CertTree := (.conflictDup 3 6 7 10)
theorem t190172_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,6,12,2,7] [] [] t190172 = true := by
  decide +kernel
def t190171 : CertTree := (.conflictDup 1 3 5 7)
theorem t190171_ok : checkTreeNode 11 72 13 [1,4,12,3,8,10,6,0,2,7] [] [] t190171 = true := by
  decide +kernel
def t190170 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t190170_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,6,0,2,7] [12] [] t190170 = true := by
  decide +kernel
def t190169 : CertTree := (.conflictDup 4 6 6 10)
theorem t190169_ok : checkTreeNode 11 72 13 [1,4,0,3,11,12,6,7,2,8] [] [] t190169 = true := by
  decide +kernel
def t190168 : CertTree := (.conflictDup 0 3 7 10)
theorem t190168_ok : checkTreeNode 11 72 13 [1,4,12,3,11,0,6,7,2,8] [] [] t190168 = true := by
  decide +kernel
def t190167 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190167_ok : checkTreeNode 11 72 13 [1,4,0,3,11,0,6,7,2,8] [12] [] t190167 = true := by
  decide +kernel
def t190166 : CertTree := (.conflictDup 5 7 7 9)
theorem t190166_ok : checkTreeNode 11 72 13 [1,4,0,3,7,8,6,12,2,9] [] [] t190166 = true := by
  decide +kernel
def t190165 : CertTree := (.conflictDup 2 4 4 6)
theorem t190165_ok : checkTreeNode 11 72 13 [1,4,12,3,7,8,6,0,2,9] [] [] t190165 = true := by
  decide +kernel
def t190164 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190164_ok : checkTreeNode 11 72 13 [1,4,0,3,7,8,6,0,2,9] [12] [] t190164 = true := by
  decide +kernel
def t190163 : CertTree := (.branch false t211188 [(2,t211189),(6,t211190)])
theorem t190163_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,0,10,2,7] [] [] t190163 = true := by
  dsimp only [t190163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211188_ok,t211189_ok,t211190_ok]
  decide +kernel
def t190162 : CertTree := (.conflictDup 4 6 7 9)
theorem t190162_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,10,12,2,7] [] [] t190162 = true := by
  decide +kernel
def t190161 : CertTree := (.conflictDup 1 3 5 7)
theorem t190161_ok : checkTreeNode 11 72 13 [1,4,12,3,8,6,10,0,2,7] [] [] t190161 = true := by
  decide +kernel
def t190160 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190160_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,10,0,2,7] [12] [] t190160 = true := by
  decide +kernel
def t190159 : CertTree := (.branch false t211185 [(2,t211186),(6,t211187)])
theorem t190159_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,0,7,2,10] [] [] t190159 = true := by
  dsimp only [t190159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211185_ok,t211186_ok,t211187_ok]
  decide +kernel
def t190158 : CertTree := (.conflictDup 5 7 7 9)
theorem t190158_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,8,12,2,9] [] [] t190158 = true := by
  decide +kernel
def t190157 : CertTree := (.conflictDup 1 3 3 6)
theorem t190157_ok : checkTreeNode 11 72 13 [1,4,12,3,7,6,8,0,2,9] [] [] t190157 = true := by
  decide +kernel
def t190156 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190156_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,8,0,2,9] [12] [] t190156 = true := by
  decide +kernel
def t160413 : CertTree := (.branch false t190189 [(2,t190190),(4,t190191)])
theorem t160413_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,10,6,2,7] [] [] t160413 = true := by
  dsimp only [t160413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190189_ok,t190190_ok,t190191_ok]
  decide +kernel
def t160412 : CertTree := (.branch false t190186 [(2,t190187),(5,t190188)])
theorem t160412_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,10,6,2,7] [] [] t160412 = true := by
  dsimp only [t160412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190186_ok,t190187_ok,t190188_ok]
  decide +kernel
def t160411 : CertTree := (.conflictDup 1 3 7 10)
theorem t160411_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,10,6,2,7] [] [] t160411 = true := by
  decide +kernel
def t160410 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160410_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,10,6,2,7] [11] [] t160410 = true := by
  decide +kernel
def t160409 : CertTree := (.branch false t190183 [(2,t190184),(4,t190185)])
theorem t160409_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,11,6,2,7] [] [] t160409 = true := by
  dsimp only [t160409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190183_ok,t190184_ok,t190185_ok]
  decide +kernel
def t160408 : CertTree := (.branch false t190180 [(2,t190181),(6,t190182)])
theorem t160408_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,0,6,2,7] [] [] t160408 = true := by
  dsimp only [t160408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190180_ok,t190181_ok,t190182_ok]
  decide +kernel
def t160407 : CertTree := (.conflictDup 1 3 7 10)
theorem t160407_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,0,6,2,7] [] [] t160407 = true := by
  decide +kernel
def t160406 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160406_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,0,6,2,7] [11] [] t160406 = true := by
  decide +kernel
def t160405 : CertTree := (.branch false t190177 [(2,t190178),(5,t190179)])
theorem t160405_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,11,6,2,7] [] [] t160405 = true := by
  dsimp only [t160405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190177_ok,t190178_ok,t190179_ok]
  decide +kernel
def t160404 : CertTree := (.branch false t190174 [(2,t190175),(6,t190176)])
theorem t160404_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,0,6,2,7] [] [] t160404 = true := by
  dsimp only [t160404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190174_ok,t190175_ok,t190176_ok]
  decide +kernel
def t160403 : CertTree := (.conflictDup 1 3 7 10)
theorem t160403_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,0,6,2,7] [] [] t160403 = true := by
  decide +kernel
def t160402 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160402_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,0,6,2,7] [11] [] t160402 = true := by
  decide +kernel
def t160401 : CertTree := (.conflictDup 5 7 7 10)
theorem t160401_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,6,8,2,7] [] [] t160401 = true := by
  decide +kernel
def t160400 : CertTree := (.conflictDup 3 5 6 8)
theorem t160400_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,6,8,2,7] [] [] t160400 = true := by
  decide +kernel
def t160399 : CertTree := (.conflictDup 0 3 6 9)
theorem t160399_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,6,8,2,7] [] [] t160399 = true := by
  decide +kernel
def t160398 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160398_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,6,8,2,7] [11] [] t160398 = true := by
  decide +kernel
def t160397 : CertTree := (.conflictDup 4 6 7 10)
theorem t160397_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,6,10,2,7] [] [] t160397 = true := by
  decide +kernel
def t160396 : CertTree := (.conflictDup 0 4 7 10)
theorem t160396_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,6,10,2,7] [] [] t160396 = true := by
  decide +kernel
def t160395 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160395_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,6,10,2,7] [11] [] t160395 = true := by
  decide +kernel
def t160394 : CertTree := (.conflictDup 3 5 7 9)
theorem t160394_ok : checkTreeNode 11 72 12 [1,4,0,3,10,8,6,11,2,7] [] [] t160394 = true := by
  decide +kernel
def t160393 : CertTree := (.conflictDup 2 4 5 7)
theorem t160393_ok : checkTreeNode 11 72 12 [1,4,11,3,10,8,6,0,2,7] [] [] t160393 = true := by
  decide +kernel
def t160392 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160392_ok : checkTreeNode 11 72 12 [1,4,0,3,10,8,6,0,2,7] [11] [] t160392 = true := by
  decide +kernel
def t160391 : CertTree := (.advance 7 9 t190173)
theorem t160391_ok : checkTreeNode 11 72 12 [1,4,0,3,8,0,6,10,2,7] [] [] t160391 = true := by
  dsimp only [t160391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190173_ok]
  decide +kernel
def t160390 : CertTree := (.branch false t190170 [(2,t190171),(7,t190172)])
theorem t160390_ok : checkTreeNode 11 72 12 [1,4,0,3,8,10,6,0,2,7] [] [] t160390 = true := by
  dsimp only [t160390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190170_ok,t190171_ok,t190172_ok]
  decide +kernel
def t160389 : CertTree := (.conflictDup 5 7 7 10)
theorem t160389_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,6,7,2,8] [] [] t160389 = true := by
  decide +kernel
def t160388 : CertTree := (.branch false t190167 [(2,t190168),(5,t190169)])
theorem t160388_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,6,7,2,8] [] [] t160388 = true := by
  dsimp only [t160388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190167_ok,t190168_ok,t190169_ok]
  decide +kernel
def t160387 : CertTree := (.conflictDup 1 3 6 9)
theorem t160387_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,6,7,2,8] [] [] t160387 = true := by
  decide +kernel
def t160386 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160386_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,6,7,2,8] [11] [] t160386 = true := by
  decide +kernel
def t160385 : CertTree := (.conflictDup 5 7 7 9)
theorem t160385_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,6,11,2,8] [] [] t160385 = true := by
  decide +kernel
def t160384 : CertTree := (.conflictDup 0 3 4 6)
theorem t160384_ok : checkTreeNode 11 72 12 [1,4,11,3,9,7,6,0,2,8] [] [] t160384 = true := by
  decide +kernel
def t160383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160383_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,6,0,2,8] [11] [] t160383 = true := by
  decide +kernel
def t160382 : CertTree := (.branch false t190164 [(2,t190165),(7,t190166)])
theorem t160382_ok : checkTreeNode 11 72 12 [1,4,0,3,7,8,6,0,2,9] [] [] t160382 = true := by
  dsimp only [t160382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190164_ok,t190165_ok,t190166_ok]
  decide +kernel
def t160381 : CertTree := (.conflictDup 5 7 7 10)
theorem t160381_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,11,8,2,7] [] [] t160381 = true := by
  decide +kernel
def t160380 : CertTree := (.conflictDup 4 6 7 10)
theorem t160380_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,0,8,2,7] [] [] t160380 = true := by
  decide +kernel
def t160379 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t160379_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,0,8,2,7] [] [] t160379 = true := by
  decide +kernel
def t160378 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160378_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,0,8,2,7] [11] [] t160378 = true := by
  decide +kernel
def t160377 : CertTree := (.conflictDup 3 6 6 9)
theorem t160377_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,8,10,2,7] [] [] t160377 = true := by
  decide +kernel
def t160376 : CertTree := (.conflictDup 0 4 7 10)
theorem t160376_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,8,10,2,7] [] [] t160376 = true := by
  decide +kernel
def t160375 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160375_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,8,10,2,7] [11] [] t160375 = true := by
  decide +kernel
def t160374 : CertTree := (.conflictDup 3 5 7 9)
theorem t160374_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,8,11,2,7] [] [] t160374 = true := by
  decide +kernel
def t160373 : CertTree := (.conflictDup 2 4 5 7)
theorem t160373_ok : checkTreeNode 11 72 12 [1,4,11,3,10,6,8,0,2,7] [] [] t160373 = true := by
  decide +kernel
def t160372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160372_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,8,0,2,7] [11] [] t160372 = true := by
  decide +kernel
def t160371 : CertTree := (.advance 7 9 t190163)
theorem t160371_ok : checkTreeNode 11 72 12 [1,4,0,3,8,6,0,10,2,7] [] [] t160371 = true := by
  dsimp only [t160371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190163_ok]
  decide +kernel
def t160370 : CertTree := (.branch false t190160 [(2,t190161),(7,t190162)])
theorem t160370_ok : checkTreeNode 11 72 12 [1,4,0,3,8,6,10,0,2,7] [] [] t160370 = true := by
  dsimp only [t160370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190160_ok,t190161_ok,t190162_ok]
  decide +kernel
def t160369 : CertTree := (.conflictDup 5 7 7 10)
theorem t160369_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,11,7,2,8] [] [] t160369 = true := by
  decide +kernel
def t160368 : CertTree := (.conflictDup 4 6 7 10)
theorem t160368_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,0,7,2,8] [] [] t160368 = true := by
  decide +kernel
def t160367 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t160367_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,0,7,2,8] [] [] t160367 = true := by
  decide +kernel
def t160366 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160366_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,0,7,2,8] [11] [] t160366 = true := by
  decide +kernel
def t160365 : CertTree := (.advance 8 10 t190159)
theorem t160365_ok : checkTreeNode 11 72 12 [1,4,0,3,8,6,0,7,2,10] [] [] t160365 = true := by
  dsimp only [t160365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190159_ok]
  decide +kernel
def t160364 : CertTree := (.conflictDup 5 7 7 9)
theorem t160364_ok : checkTreeNode 11 72 12 [1,4,0,3,9,6,7,11,2,8] [] [] t160364 = true := by
  decide +kernel
def t160363 : CertTree := (.conflictDup 1 3 4 6)
theorem t160363_ok : checkTreeNode 11 72 12 [1,4,11,3,9,6,7,0,2,8] [] [] t160363 = true := by
  decide +kernel
def t160362 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160362_ok : checkTreeNode 11 72 12 [1,4,0,3,9,6,7,0,2,8] [11] [] t160362 = true := by
  decide +kernel
def t160361 : CertTree := (.branch false t190156 [(2,t190157),(7,t190158)])
theorem t160361_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,8,0,2,9] [] [] t160361 = true := by
  dsimp only [t160361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190156_ok,t190157_ok,t190158_ok]
  decide +kernel
def t124113 : CertTree := (.branch false t160410 [(2,t160411),(4,t160412),(5,t160413)])
theorem t124113_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,10,6,2,7] [] [] t124113 = true := by
  dsimp only [t124113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160410_ok,t160411_ok,t160412_ok,t160413_ok]
  decide +kernel
def t124112 : CertTree := (.branch false t160406 [(2,t160407),(4,t160408),(6,t160409)])
theorem t124112_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,0,6,2,7] [] [] t124112 = true := by
  dsimp only [t124112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160406_ok,t160407_ok,t160408_ok,t160409_ok]
  decide +kernel
def t124111 : CertTree := (.branch false t160402 [(2,t160403),(5,t160404),(6,t160405)])
theorem t124111_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,0,6,2,7] [] [] t124111 = true := by
  dsimp only [t124111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160402_ok,t160403_ok,t160404_ok,t160405_ok]
  decide +kernel
def t124110 : CertTree := (.conflictDup 0 3 7 10)
theorem t124110_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,0,6,2,7] [] [] t124110 = true := by
  decide +kernel
def t124109 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t124109_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,0,6,2,7] [10] [] t124109 = true := by
  decide +kernel
def t124108 : CertTree := (.conflictDup 5 7 7 10)
theorem t124108_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,7,6,2,9] [] [] t124108 = true := by
  decide +kernel
def t124107 : CertTree := (.conflictDup 3 5 6 8)
theorem t124107_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,7,6,2,9] [] [] t124107 = true := by
  decide +kernel
def t124106 : CertTree := (.conflictDup 1 4 7 10)
theorem t124106_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,7,6,2,9] [] [] t124106 = true := by
  decide +kernel
def t124105 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124105_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,6,2,9] [10] [] t124105 = true := by
  decide +kernel
def t124104 : CertTree := (.conflictDup 5 7 7 10)
theorem t124104_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,6,2,9] [] [] t124104 = true := by
  decide +kernel
def t124103 : CertTree := (.conflictDup 4 6 7 10)
theorem t124103_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,6,2,9] [] [] t124103 = true := by
  decide +kernel
def t124102 : CertTree := (.conflictDup 1 4 7 10)
theorem t124102_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,6,2,9] [] [] t124102 = true := by
  decide +kernel
def t124101 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124101_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,6,2,9] [10] [] t124101 = true := by
  decide +kernel
def t124100 : CertTree := (.conflictDup 3 5 8 10)
theorem t124100_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,6,2,10] [] [] t124100 = true := by
  decide +kernel
def t124099 : CertTree := (.conflictDup 4 6 6 8)
theorem t124099_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,10,6,2,0] [] [] t124099 = true := by
  decide +kernel
def t124098 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124098_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,0,6,2,0] [] [] t124098 = true := by
  decide +kernel
def t124097 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124097_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,6,2,0] [10] [] t124097 = true := by
  decide +kernel
def t124096 : CertTree := (.branch false t160398 [(2,t160399),(4,t160400),(5,t160401)])
theorem t124096_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,6,8,2,7] [] [] t124096 = true := by
  dsimp only [t124096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160398_ok,t160399_ok,t160400_ok,t160401_ok]
  decide +kernel
def t124095 : CertTree := (.branch false t160395 [(2,t160396),(4,t160397)])
theorem t124095_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,6,10,2,7] [] [] t124095 = true := by
  dsimp only [t124095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160395_ok,t160396_ok,t160397_ok]
  decide +kernel
def t124094 : CertTree := (.branch false t160392 [(2,t160393),(7,t160394)])
theorem t124094_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,6,0,2,7] [] [] t124094 = true := by
  dsimp only [t124094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160392_ok,t160393_ok,t160394_ok]
  decide +kernel
def t124093 : CertTree := (.conflictDup 1 3 5 7)
theorem t124093_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,6,0,2,7] [] [] t124093 = true := by
  decide +kernel
def t124092 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124092_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,6,0,2,7] [10] [] t124092 = true := by
  decide +kernel
def t124091 : CertTree := (.advance 3 5 t160391)
theorem t124091_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,6,10,2,7] [] [] t124091 = true := by
  dsimp only [t124091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160391_ok]
  decide +kernel
def t124090 : CertTree := (.advance 3 5 t160390)
theorem t124090_ok : checkTreeNode 11 72 11 [1,4,0,3,8,10,6,0,2,7] [] [] t124090 = true := by
  dsimp only [t124090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160390_ok]
  decide +kernel
def t124089 : CertTree := (.dual 10001 [(1667,p 0x2a4a0e3c63143188),(1666,p 0x8420318c)] [])
theorem t124089_ok : checkTreeNode 11 72 11 [1,4,10,3,8,0,6,0,2,7] [] [] t124089 = true := by
  decide +kernel
def t124088 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124088_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,6,0,2,7] [10] [] t124088 = true := by
  decide +kernel
def t124087 : CertTree := (.branch false t160386 [(2,t160387),(4,t160388),(5,t160389)])
theorem t124087_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,6,7,2,8] [] [] t124087 = true := by
  dsimp only [t124087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160386_ok,t160387_ok,t160388_ok,t160389_ok]
  decide +kernel
def t124086 : CertTree := (.branch false t160383 [(2,t160384),(7,t160385)])
theorem t124086_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,6,0,2,8] [] [] t124086 = true := by
  dsimp only [t124086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160383_ok,t160384_ok,t160385_ok]
  decide +kernel
def t124085 : CertTree := (.advance 8 10 t160382)
theorem t124085_ok : checkTreeNode 11 72 11 [1,4,0,3,7,8,6,0,2,9] [] [] t124085 = true := by
  dsimp only [t124085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160382_ok]
  decide +kernel
def t124084 : CertTree := (.branch false t160378 [(2,t160379),(4,t160380),(6,t160381)])
theorem t124084_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,8,2,7] [] [] t124084 = true := by
  dsimp only [t124084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160378_ok,t160379_ok,t160380_ok,t160381_ok]
  decide +kernel
def t124083 : CertTree := (.branch false t160375 [(2,t160376),(4,t160377)])
theorem t124083_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,8,10,2,7] [] [] t124083 = true := by
  dsimp only [t124083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160375_ok,t160376_ok,t160377_ok]
  decide +kernel
def t124082 : CertTree := (.branch false t160372 [(2,t160373),(7,t160374)])
theorem t124082_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,8,0,2,7] [] [] t124082 = true := by
  dsimp only [t124082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160372_ok,t160373_ok,t160374_ok]
  decide +kernel
def t124081 : CertTree := (.conflictDup 1 3 5 7)
theorem t124081_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,8,0,2,7] [] [] t124081 = true := by
  decide +kernel
def t124080 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124080_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,8,0,2,7] [10] [] t124080 = true := by
  decide +kernel
def t124079 : CertTree := (.advance 3 5 t160371)
theorem t124079_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,10,2,7] [] [] t124079 = true := by
  dsimp only [t124079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160371_ok]
  decide +kernel
def t124078 : CertTree := (.advance 3 5 t160370)
theorem t124078_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,10,0,2,7] [] [] t124078 = true := by
  dsimp only [t124078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160370_ok]
  decide +kernel
def t124077 : CertTree := (.conflictDup 1 3 4 6)
theorem t124077_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,0,0,2,7] [] [] t124077 = true := by
  decide +kernel
def t124076 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t124076_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,0,2,7] [10] [] t124076 = true := by
  decide +kernel
def t124075 : CertTree := (.branch false t160366 [(2,t160367),(4,t160368),(6,t160369)])
theorem t124075_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,7,2,8] [] [] t124075 = true := by
  dsimp only [t124075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160366_ok,t160367_ok,t160368_ok,t160369_ok]
  decide +kernel
def t124074 : CertTree := (.advance 3 5 t160365)
theorem t124074_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,7,2,10] [] [] t124074 = true := by
  dsimp only [t124074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160365_ok]
  decide +kernel
def t124073 : CertTree := (.conflictDup 3 6 6 8)
theorem t124073_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,10,7,2,0] [] [] t124073 = true := by
  decide +kernel
def t124072 : CertTree := (.conflictDup 1 3 4 6)
theorem t124072_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,0,7,2,0] [] [] t124072 = true := by
  decide +kernel
def t124071 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124071_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,7,2,0] [10] [] t124071 = true := by
  decide +kernel
def t124070 : CertTree := (.branch false t160362 [(2,t160363),(7,t160364)])
theorem t124070_ok : checkTreeNode 11 72 11 [1,4,0,3,9,6,7,0,2,8] [] [] t124070 = true := by
  dsimp only [t124070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160362_ok,t160363_ok,t160364_ok]
  decide +kernel
def t124069 : CertTree := (.advance 8 10 t160361)
theorem t124069_ok : checkTreeNode 11 72 11 [1,4,0,3,7,6,8,0,2,9] [] [] t124069 = true := by
  dsimp only [t124069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160361_ok]
  decide +kernel
def t85291 : CertTree := (.branch false t124109 [(2,t124110),(4,t124111),(5,t124112),(6,t124113)])
theorem t85291_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,0,6,2,7] [] [] t85291 = true := by
  dsimp only [t85291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124109_ok,t124110_ok,t124111_ok,t124112_ok,t124113_ok]
  decide +kernel
def t85290 : CertTree := (.branch false t124105 [(2,t124106),(4,t124107),(5,t124108)])
theorem t85290_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,6,2,9] [] [] t85290 = true := by
  dsimp only [t85290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124105_ok,t124106_ok,t124107_ok,t124108_ok]
  decide +kernel
def t85289 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t85289_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,7,6,2,0] [] [] t85289 = true := by
  decide +kernel
def t85288 : CertTree := (.dual 7 [(1,p 0xa94a48a520528e4c731431882c418820c2)] [])
theorem t85288_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,7,6,2,0] [] [] t85288 = true := by
  decide +kernel
def t85287 : CertTree := (.conflictDup 1 3 6 8)
theorem t85287_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,7,6,2,0] [] [] t85287 = true := by
  decide +kernel
def t85286 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t85286_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,6,2,0] [9] [] t85286 = true := by
  decide +kernel
def t85285 : CertTree := (.branch false t124101 [(2,t124102),(4,t124103),(6,t124104)])
theorem t85285_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,6,2,9] [] [] t85285 = true := by
  dsimp only [t85285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124101_ok,t124102_ok,t124103_ok,t124104_ok]
  decide +kernel
def t85284 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t85284_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,6,2,0] [] [] t85284 = true := by
  decide +kernel
def t85283 : CertTree := (.branch false t124097 [(2,t124098),(6,t124099),(9,t124100)])
theorem t85283_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,6,2,0] [] [] t85283 = true := by
  dsimp only [t85283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124097_ok,t124098_ok,t124099_ok,t124100_ok]
  decide +kernel
def t85282 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t85282_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,6,2,0] [] [] t85282 = true := by
  decide +kernel
def t85281 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t85281_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,6,2,0] [9] [] t85281 = true := by
  decide +kernel
def t85280 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t85280_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,6,2,9] [] [] t85280 = true := by
  decide +kernel
def t85279 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(3334,p 0x5294)] [])
theorem t85279_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,9,6,2,0] [] [] t85279 = true := by
  decide +kernel
def t85278 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t85278_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,0,6,2,0] [] [] t85278 = true := by
  decide +kernel
def t85277 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t85277_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,0,6,2,0] [] [] t85277 = true := by
  decide +kernel
def t85276 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t85276_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,6,2,0] [9] [] t85276 = true := by
  decide +kernel
def t85275 : CertTree := (.advance 7 9 t124096)
theorem t85275_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,8,2,7] [] [] t85275 = true := by
  dsimp only [t85275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124096_ok]
  decide +kernel
def t85274 : CertTree := (.branch false t124092 [(2,t124093),(4,t124094),(7,t124095)])
theorem t85274_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,6,0,2,7] [] [] t85274 = true := by
  dsimp only [t85274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124092_ok,t124093_ok,t124094_ok,t124095_ok]
  decide +kernel
def t85273 : CertTree := (.branch false t124088 [(2,t124089),(5,t124090),(7,t124091)])
theorem t85273_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,6,0,2,7] [] [] t85273 = true := by
  dsimp only [t85273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124088_ok,t124089_ok,t124090_ok,t124091_ok]
  decide +kernel
def t85272 : CertTree := (.advance 8 10 t124087)
theorem t85272_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,7,2,8] [] [] t85272 = true := by
  dsimp only [t85272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124087_ok]
  decide +kernel
def t85271 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t85271_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,9,2,8] [] [] t85271 = true := by
  decide +kernel
def t85270 : CertTree := (.advance 8 10 t124086)
theorem t85270_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,6,0,2,8] [] [] t85270 = true := by
  dsimp only [t85270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124086_ok]
  decide +kernel
def t85269 : CertTree := (.conflictDup 1 3 5 7)
theorem t85269_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,6,0,2,8] [] [] t85269 = true := by
  decide +kernel
def t85268 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t85268_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,0,2,8] [9] [] t85268 = true := by
  decide +kernel
def t85267 : CertTree := (.conflictDup 3 5 8 10)
theorem t85267_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,0,2,9] [] [] t85267 = true := by
  decide +kernel
def t85266 : CertTree := (.conflictDup 3 5 7 9)
theorem t85266_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,9,2,0] [] [] t85266 = true := by
  decide +kernel
def t85265 : CertTree := (.conflictDup 1 3 5 7)
theorem t85265_ok : checkTreeNode 11 72 10 [1,4,9,3,8,7,6,0,2,0] [] [] t85265 = true := by
  decide +kernel
def t85264 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t85264_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,0,2,0] [9] [] t85264 = true := by
  decide +kernel
def t85263 : CertTree := (.advance 3 5 t124085)
theorem t85263_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,0,2,9] [] [] t85263 = true := by
  dsimp only [t85263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124085_ok]
  decide +kernel
def t85262 : CertTree := (.conflictDup 4 6 6 8)
theorem t85262_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,9,2,0] [] [] t85262 = true := by
  decide +kernel
def t85261 : CertTree := (.conflictDup 0 3 5 7)
theorem t85261_ok : checkTreeNode 11 72 10 [1,4,9,3,7,8,6,0,2,0] [] [] t85261 = true := by
  decide +kernel
def t85260 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t85260_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,0,2,0] [9] [] t85260 = true := by
  decide +kernel
def t85259 : CertTree := (.advance 7 9 t124084)
theorem t85259_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,8,2,7] [] [] t85259 = true := by
  dsimp only [t85259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124084_ok]
  decide +kernel
def t85258 : CertTree := (.branch false t124080 [(2,t124081),(4,t124082),(7,t124083)])
theorem t85258_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,8,0,2,7] [] [] t85258 = true := by
  dsimp only [t85258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124080_ok,t124081_ok,t124082_ok,t124083_ok]
  decide +kernel
def t85257 : CertTree := (.branch false t124076 [(2,t124077),(6,t124078),(7,t124079)])
theorem t85257_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,0,2,7] [] [] t85257 = true := by
  dsimp only [t85257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124076_ok,t124077_ok,t124078_ok,t124079_ok]
  decide +kernel
def t85256 : CertTree := (.advance 8 10 t124075)
theorem t85256_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,7,2,8] [] [] t85256 = true := by
  dsimp only [t85256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124075_ok]
  decide +kernel
def t85255 : CertTree := (.branch false t124071 [(2,t124072),(6,t124073),(9,t124074)])
theorem t85255_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,7,2,0] [] [] t85255 = true := by
  dsimp only [t85255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124071_ok,t124072_ok,t124073_ok,t124074_ok]
  decide +kernel
def t85254 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t85254_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,9,2,8] [] [] t85254 = true := by
  decide +kernel
def t85253 : CertTree := (.advance 8 10 t124070)
theorem t85253_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,7,0,2,8] [] [] t85253 = true := by
  dsimp only [t85253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124070_ok]
  decide +kernel
def t85252 : CertTree := (.conflictDup 1 3 5 7)
theorem t85252_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,7,0,2,8] [] [] t85252 = true := by
  decide +kernel
def t85251 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t85251_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,0,2,8] [9] [] t85251 = true := by
  decide +kernel
def t85250 : CertTree := (.conflictDup 3 5 8 10)
theorem t85250_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,0,2,9] [] [] t85250 = true := by
  decide +kernel
def t85249 : CertTree := (.conflictDup 3 5 7 9)
theorem t85249_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,9,2,0] [] [] t85249 = true := by
  decide +kernel
def t85248 : CertTree := (.conflictDup 1 3 5 7)
theorem t85248_ok : checkTreeNode 11 72 10 [1,4,9,3,8,6,7,0,2,0] [] [] t85248 = true := by
  decide +kernel
def t85247 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t85247_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,0,2,0] [9] [] t85247 = true := by
  decide +kernel
def t85246 : CertTree := (.advance 3 5 t124069)
theorem t85246_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,0,2,9] [] [] t85246 = true := by
  dsimp only [t85246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124069_ok]
  decide +kernel
def t85245 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t85245_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,9,2,0] [] [] t85245 = true := by
  decide +kernel
def t85244 : CertTree := (.conflictDup 0 3 5 7)
theorem t85244_ok : checkTreeNode 11 72 10 [1,4,9,3,7,6,8,0,2,0] [] [] t85244 = true := by
  decide +kernel
def t85243 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t85243_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,0,2,0] [9] [] t85243 = true := by
  decide +kernel
def t51024 : CertTree := (.advance 8 10 t85291)
theorem t51024_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,6,2,7] [] [] t51024 = true := by
  dsimp only [t51024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85291_ok]
  decide +kernel
def t51023 : CertTree := (.branch false t85286 [(2,t85287),(4,t85288),(5,t85289),(9,t85290)])
theorem t51023_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,6,2,0] [] [] t51023 = true := by
  dsimp only [t51023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85286_ok,t85287_ok,t85288_ok,t85289_ok,t85290_ok]
  decide +kernel
def t51022 : CertTree := (.branch false t85281 [(2,t85282),(4,t85283),(6,t85284),(9,t85285)])
theorem t51022_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,6,2,0] [] [] t51022 = true := by
  dsimp only [t51022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85281_ok,t85282_ok,t85283_ok,t85284_ok,t85285_ok]
  decide +kernel
def t51021 : CertTree := (.branch false t85276 [(2,t85277),(5,t85278),(6,t85279),(9,t85280)])
theorem t51021_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,6,2,0] [] [] t51021 = true := by
  dsimp only [t51021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85276_ok,t85277_ok,t85278_ok,t85279_ok,t85280_ok]
  decide +kernel
def t51020 : CertTree := (.advance 8 10 t85275)
theorem t51020_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,8,2,7] [] [] t51020 = true := by
  dsimp only [t51020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85275_ok]
  decide +kernel
def t51019 : CertTree := (.advance 8 10 t85274)
theorem t51019_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,6,0,2,7] [] [] t51019 = true := by
  dsimp only [t51019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85274_ok]
  decide +kernel
def t51018 : CertTree := (.advance 8 10 t85273)
theorem t51018_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,6,0,2,7] [] [] t51018 = true := by
  dsimp only [t51018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85273_ok]
  decide +kernel
def t51017 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t51017_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,6,0,2,7] [] [] t51017 = true := by
  decide +kernel
def t51016 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51016_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,0,2,7] [8] [] t51016 = true := by
  decide +kernel
def t51015 : CertTree := (.advance 7 9 t85272)
theorem t51015_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,7,2,8] [] [] t51015 = true := by
  dsimp only [t51015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85272_ok]
  decide +kernel
def t51014 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t51014_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,6,7,2,0] [] [] t51014 = true := by
  decide +kernel
def t51013 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(3334,p 0x5294)] [])
theorem t51013_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,6,7,2,0] [] [] t51013 = true := by
  decide +kernel
def t51012 : CertTree := (.conflictDup 1 4 6 9)
theorem t51012_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,6,7,2,0] [] [] t51012 = true := by
  decide +kernel
def t51011 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t51011_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,7,2,0] [8] [] t51011 = true := by
  decide +kernel
def t51010 : CertTree := (.branch false t85268 [(2,t85269),(4,t85270),(7,t85271)])
theorem t51010_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,0,2,8] [] [] t51010 = true := by
  dsimp only [t51010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85268_ok,t85269_ok,t85270_ok,t85271_ok]
  decide +kernel
def t51009 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t51009_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,8,2,0] [] [] t51009 = true := by
  decide +kernel
def t51008 : CertTree := (.branch false t85264 [(2,t85265),(7,t85266),(9,t85267)])
theorem t51008_ok : checkTreeNode 11 72 9 [1,4,0,3,8,7,6,0,2,0] [] [] t51008 = true := by
  dsimp only [t51008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85264_ok,t85265_ok,t85266_ok,t85267_ok]
  decide +kernel
def t51007 : CertTree := (.conflictDup 0 3 5 7)
theorem t51007_ok : checkTreeNode 11 72 9 [1,4,8,3,0,7,6,0,2,0] [] [] t51007 = true := by
  decide +kernel
def t51006 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51006_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,0,2,0] [8] [] t51006 = true := by
  decide +kernel
def t51005 : CertTree := (.conflictDup 3 5 8 10)
theorem t51005_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,0,2,8] [] [] t51005 = true := by
  decide +kernel
def t51004 : CertTree := (.conflictDup 3 5 7 9)
theorem t51004_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,8,2,0] [] [] t51004 = true := by
  decide +kernel
def t51003 : CertTree := (.branch false t85260 [(2,t85261),(7,t85262),(9,t85263)])
theorem t51003_ok : checkTreeNode 11 72 9 [1,4,0,3,7,8,6,0,2,0] [] [] t51003 = true := by
  dsimp only [t51003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85260_ok,t85261_ok,t85262_ok,t85263_ok]
  decide +kernel
def t51002 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51002_ok : checkTreeNode 11 72 9 [1,4,8,3,7,0,6,0,2,0] [] [] t51002 = true := by
  decide +kernel
def t51001 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51001_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,0,2,0] [8] [] t51001 = true := by
  decide +kernel
def t51000 : CertTree := (.advance 8 10 t85259)
theorem t51000_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,8,2,7] [] [] t51000 = true := by
  dsimp only [t51000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85259_ok]
  decide +kernel
def t50999 : CertTree := (.advance 8 10 t85258)
theorem t50999_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,0,2,7] [] [] t50999 = true := by
  dsimp only [t50999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85258_ok]
  decide +kernel
def t50998 : CertTree := (.advance 8 10 t85257)
theorem t50998_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,0,2,7] [] [] t50998 = true := by
  dsimp only [t50998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85257_ok]
  decide +kernel
def t50997 : CertTree := (.dual 10002 [(286,p 0x55528e61e3148),(1143,p 0x54f1ce61a2948),(1428,p 0x133c7398314a),(1143,p 0x113c7398314a)] [])
theorem t50997_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,0,2,7] [] [] t50997 = true := by
  decide +kernel
def t50996 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50996_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,0,2,7] [8] [] t50996 = true := by
  decide +kernel
def t50995 : CertTree := (.advance 7 9 t85256)
theorem t50995_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,7,2,8] [] [] t50995 = true := by
  dsimp only [t50995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85256_ok]
  decide +kernel
def t50994 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50994_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,7,2,0] [] [] t50994 = true := by
  decide +kernel
def t50993 : CertTree := (.advance 7 9 t85255)
theorem t50993_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,7,2,0] [] [] t50993 = true := by
  dsimp only [t50993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85255_ok]
  decide +kernel
def t50992 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t50992_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,7,2,0] [] [] t50992 = true := by
  decide +kernel
def t50991 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t50991_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,7,2,0] [8] [] t50991 = true := by
  decide +kernel
def t50990 : CertTree := (.branch false t85251 [(2,t85252),(4,t85253),(7,t85254)])
theorem t50990_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,0,2,8] [] [] t50990 = true := by
  dsimp only [t50990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85251_ok,t85252_ok,t85253_ok,t85254_ok]
  decide +kernel
def t50989 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50989_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,8,2,0] [] [] t50989 = true := by
  decide +kernel
def t50988 : CertTree := (.branch false t85247 [(2,t85248),(7,t85249),(9,t85250)])
theorem t50988_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,7,0,2,0] [] [] t50988 = true := by
  dsimp only [t50988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85247_ok,t85248_ok,t85249_ok,t85250_ok]
  decide +kernel
def t50987 : CertTree := (.conflictDup 0 3 5 7)
theorem t50987_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,7,0,2,0] [] [] t50987 = true := by
  decide +kernel
def t50986 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50986_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,0,2,0] [8] [] t50986 = true := by
  decide +kernel
def t50985 : CertTree := (.conflictDup 3 5 8 10)
theorem t50985_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,0,2,8] [] [] t50985 = true := by
  decide +kernel
def t50984 : CertTree := (.conflictDup 3 5 7 9)
theorem t50984_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,8,2,0] [] [] t50984 = true := by
  decide +kernel
def t50983 : CertTree := (.branch false t85243 [(2,t85244),(7,t85245),(9,t85246)])
theorem t50983_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,8,0,2,0] [] [] t50983 = true := by
  dsimp only [t50983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85243_ok,t85244_ok,t85245_ok,t85246_ok]
  decide +kernel
def t50982 : CertTree := (.conflictDup 0 3 4 6)
theorem t50982_ok : checkTreeNode 11 72 9 [1,4,8,3,7,6,0,0,2,0] [] [] t50982 = true := by
  decide +kernel
def t50981 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50981_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,0,2,0] [8] [] t50981 = true := by
  decide +kernel
def t26152 : CertTree := (.advance 7 9 t51024)
theorem t26152_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,6,2,7] [] [] t26152 = true := by
  dsimp only [t26152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51024_ok]
  decide +kernel
def t26151 : CertTree := (.advance 7 9 t51023)
theorem t26151_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,6,2,0] [] [] t26151 = true := by
  dsimp only [t26151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51023_ok]
  decide +kernel
def t26150 : CertTree := (.advance 7 9 t51022)
theorem t26150_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,6,2,0] [] [] t26150 = true := by
  dsimp only [t26150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51022_ok]
  decide +kernel
def t26149 : CertTree := (.advance 7 9 t51021)
theorem t26149_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,6,2,0] [] [] t26149 = true := by
  dsimp only [t26149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51021_ok]
  decide +kernel
def t26148 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t26148_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,6,2,0] [] [] t26148 = true := by
  decide +kernel
def t26147 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t26147_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,6,2,0] [7] [] t26147 = true := by
  decide +kernel
def t26146 : CertTree := (.branch false t51016 [(2,t51017),(4,t51018),(5,t51019),(7,t51020)])
theorem t26146_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,0,2,7] [] [] t26146 = true := by
  dsimp only [t26146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51016_ok,t51017_ok,t51018_ok,t51019_ok,t51020_ok]
  decide +kernel
def t26145 : CertTree := (.branch false t51011 [(2,t51012),(4,t51013),(5,t51014),(9,t51015)])
theorem t26145_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,7,2,0] [] [] t26145 = true := by
  dsimp only [t26145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51011_ok,t51012_ok,t51013_ok,t51014_ok,t51015_ok]
  decide +kernel
def t26144 : CertTree := (.branch false t51006 [(2,t51007),(4,t51008),(7,t51009),(9,t51010)])
theorem t26144_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,6,0,2,0] [] [] t26144 = true := by
  dsimp only [t26144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51006_ok,t51007_ok,t51008_ok,t51009_ok,t51010_ok]
  decide +kernel
def t26143 : CertTree := (.branch false t51001 [(2,t51002),(5,t51003),(7,t51004),(9,t51005)])
theorem t26143_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,6,0,2,0] [] [] t26143 = true := by
  dsimp only [t26143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51001_ok,t51002_ok,t51003_ok,t51004_ok,t51005_ok]
  decide +kernel
def t26142 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26142_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,6,0,2,0] [] [] t26142 = true := by
  decide +kernel
def t26141 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t26141_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,0,2,0] [7] [] t26141 = true := by
  decide +kernel
def t26140 : CertTree := (.branch false t50996 [(2,t50997),(4,t50998),(6,t50999),(7,t51000)])
theorem t26140_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,0,2,7] [] [] t26140 = true := by
  dsimp only [t26140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50996_ok,t50997_ok,t50998_ok,t50999_ok,t51000_ok]
  decide +kernel
def t26139 : CertTree := (.branch false t50991 [(2,t50992),(4,t50993),(6,t50994),(9,t50995)])
theorem t26139_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,7,2,0] [] [] t26139 = true := by
  dsimp only [t26139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50991_ok,t50992_ok,t50993_ok,t50994_ok,t50995_ok]
  decide +kernel
def t26138 : CertTree := (.branch false t50986 [(2,t50987),(4,t50988),(7,t50989),(9,t50990)])
theorem t26138_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,7,0,2,0] [] [] t26138 = true := by
  dsimp only [t26138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50986_ok,t50987_ok,t50988_ok,t50989_ok,t50990_ok]
  decide +kernel
def t26137 : CertTree := (.branch false t50981 [(2,t50982),(6,t50983),(7,t50984),(9,t50985)])
theorem t26137_ok : checkTreeNode 11 72 8 [1,4,0,3,7,6,0,0,2,0] [] [] t26137 = true := by
  dsimp only [t26137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50981_ok,t50982_ok,t50983_ok,t50984_ok,t50985_ok]
  decide +kernel
def t26136 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t26136_ok : checkTreeNode 11 72 8 [1,4,7,3,0,6,0,0,2,0] [] [] t26136 = true := by
  decide +kernel
def t26135 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t26135_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,0,2,0] [7] [] t26135 = true := by
  decide +kernel
def t10650 : CertTree := (.branch false t26147 [(2,t26148),(4,t26149),(5,t26150),(6,t26151),(9,t26152)])
theorem t10650_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,6,2,0] [] [] t10650 = true := by
  dsimp only [t10650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26147_ok,t26148_ok,t26149_ok,t26150_ok,t26151_ok,t26152_ok]
  decide +kernel
def t10649 : CertTree := (.branch false t26141 [(2,t26142),(4,t26143),(5,t26144),(7,t26145),(9,t26146)])
theorem t10649_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,6,0,2,0] [] [] t10649 = true := by
  dsimp only [t10649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26141_ok,t26142_ok,t26143_ok,t26144_ok,t26145_ok,t26146_ok]
  decide +kernel
def t10648 : CertTree := (.branch false t26135 [(2,t26136),(4,t26137),(6,t26138),(7,t26139),(9,t26140)])
theorem t10648_ok : checkTreeNode 11 72 7 [1,4,0,3,0,6,0,0,2,0] [] [] t10648 = true := by
  dsimp only [t10648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26135_ok,t26136_ok,t26137_ok,t26138_ok,t26139_ok,t26140_ok]
  decide +kernel
end Pure11L72
